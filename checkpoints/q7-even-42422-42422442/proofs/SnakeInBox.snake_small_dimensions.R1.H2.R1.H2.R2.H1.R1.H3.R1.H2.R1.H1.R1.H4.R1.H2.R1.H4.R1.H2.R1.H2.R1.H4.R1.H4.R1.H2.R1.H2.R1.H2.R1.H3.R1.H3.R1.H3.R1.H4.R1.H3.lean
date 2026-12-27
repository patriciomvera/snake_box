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
private def s34649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 9445669804630327558180) (lf 57349)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557171377) (lf 95663149350958) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 1153059504457252902) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 3178869) (lf 8560226100085774745656) (lf 1122313)) (node (lf 131403384971407) (lf 6715425576528734748700) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 9372026958916594040896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192107185) (lf 1130538759688732742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 810737553727979550) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 6715425577628246376478) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1130493675819008012) (lf 778333) (lf 778333)) (node (lf 2105577) (lf 7305703361494888349704) (lf 2105577) (lf 2105577))) (node (node (lf 999903581552459926) (lf 864786796906020910) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 864791188308672552) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1107970730417373204) (lf 1990891) (lf 1990891)) (node (lf 3358995) (lf 8781713105571002810380) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1204363) (lf 3440973) (lf 8560118003799113007142) (lf 1204363)) (node (lf 8633859947400709554314) (lf 131948912312355) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 132507057627309) (lf 1130537658700693552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093899) (lf 3506557) (lf 9445669823322025230406) (lf 112710479093899)) (node (lf 4362477615) (lf 864776895999770652) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 6443155540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419117745) (lf 1071984265065775208) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516339626117) (lf 1080971123556745246) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7527136360068471586846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1062934733606715404) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 8707745983091911983112) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 107214464008244) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 112155823800360) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 1130538756467507222) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 9445669792535699652622) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9445804913718660546598) (lf 9463472261)) (node (lf 97318390243469) (lf 711654508803112988) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 9372026952319524274228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17114734831) (lf 1130533261190987832) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938911371) (lf 774708756574732316) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475564880044) (lf 1080949679992864796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770662473870) (lf 1130484879457419272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662517) (lf 1153059509691744372) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416376981) (lf 112155286634531) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 86867190644766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 828747553117241358) (lf 761933) (lf 761933)) (node (lf 8658083937) (lf 6493893502061884063756) (lf 8658083937) (lf 8658083937))) (node (node (lf 810742502000967812) (lf 1144014371850010678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12684992669) (lf 810742496564248620) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 1130531060825522212) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 8707691947592964833302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 8707800048277673082928) (lf 1543626759)) (node (lf 61026184060943) (lf 6715389547731715719196) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 1144014369366736950) (lf 15772262603) (lf 15772262603)) (node (lf 70926084202601) (lf 1130533261996294212) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 663567) (lf 107212853395484) (lf 663567) (lf 663567)) (node (lf 64324987412517) (lf 774706002158518302) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055068520594) (lf 1130517864806744072) (lf 133055068520594) (lf 133055068520594)) (node (lf 1144050111280365750) (lf 6125057697579801018376) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269899) (lf 864785690951942188) (lf 1269899) (lf 1269899)) (node (lf 12416639157) (lf 810743593928343592) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1130493676355878932) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8560081960708442816524) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 1144019869408149568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114341567) (lf 1144008871808499756) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 882796796832153638) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 9002803831672416895012) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 9076861023945032040484) (lf 286731)) (node (lf 57727649128457) (lf 6443139139) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 918829987938271278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7584194667) (lf 1130511270421233712) (lf 7584194667) (lf 7584194667))) (node (node (lf 1138699) (lf 3162487) (lf 9445777902016500924472) (lf 1138699)) (node (lf 8781442908838841073806) (lf 810733700605444124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 6443139144) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363537) (lf 1130531063778312272) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161436819) (lf 864780749256523806) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 810734800117071902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 792718755963994124) (lf 778315) (lf 778315)) (node (lf 1153056760913526968) (lf 8781442887394336833544) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 4362330141) (lf 107214061436974) (lf 4362330141) (lf 4362330141)) (node (lf 2056381) (lf 100061329932328) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 792718756635082774) (lf 1990819) (lf 1990819)) (node (lf 3277079) (lf 6125057700878335901710) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3375445) (lf 9445561719338782097446) (lf 1597587)) (node (lf 59926672416805) (lf 139648916504672) (lf 59926672416805) (lf 59926672416805)) (node (lf 55531042086981) (lf 9371810779537410097204) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994218401956012) (lf 1153018272033013808) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112711552966797) (lf 3408255) (lf 9445795929609149972560) (lf 112711552966797)) (node (lf 4362477613) (lf 9371810766343270563868) (lf 4362477613) (lf 4362477613)) (node (lf 16040730823) (lf 139646433230934) (lf 16040730823) (lf 16040730823)) (node (lf 9445818464107209818288) (lf 1153059508886437992) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47830836371463) (lf 94560953106467) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730988573316399126) (lf 8855301933377975222302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 1098955282677194764) (lf 1728667) (lf 1728667)) (node (lf 14093889002893308969054) (lf 8707754990291166740488) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 532541) (lf 6443139112) (lf 532541) (lf 532541)) (node (lf 15638241445) (lf 1130494776941264932) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 6494001592850987663380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 7674674293757002055728) (lf 10000375941)) (node (lf 103915460010125) (lf 774704900767809564) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 1130538758749208632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480967) (lf 810737553593761820) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 783713199668396062) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 747672307484549128) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260759) (lf 6493884492663606050824) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1515671) (lf 13087014952) (lf 1515671) (lf 1515671)) (node (lf 1515577) (lf 86867861749790) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 8657969249) (lf 8559955859918876213260) (lf 8657969249) (lf 8657969249))) (node (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 819749696624312364) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1130537657895387172) (lf 7986798663) (lf 7986798663)) (node (lf 3440943) (lf 7674593222366639472676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 9003056039848619868208) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 774704903586414620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 918839882871832640) (lf 1679437) (lf 1679437)) (node (lf 70926084186217) (lf 1130537660042870852) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5435924489) (lf 1080953531236483100) (lf 5435924489) (lf 5435924489)) (node (lf 64324987297813) (lf 8855211861385427648542) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200348022960848916) (lf 1130533257969762312) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896633) (lf 8560027915313891016712) (lf 16577896633) (lf 16577896633))) (node (node (lf 103914386137229) (lf 918841537910636588) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 95663283355688) (lf 12953526453) (lf 12953526453)) (node (lf 942183) (lf 828747553519894548) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 9445525676248111906828) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 112163272884296) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819226783) (lf 1144008871808598060) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 1130517866820010022) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277113) (lf 8560118002699601379364) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 6789194543922755797030) (lf 1138821)) (node (lf 1400875) (lf 139651063988308) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 95663954772014) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584194605) (lf 1130517867491098672) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3449251) (lf 7674737355146901635140) (lf 11476787339)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 139646433230920) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 1130534362313244752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 7084369466302363254814) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765570287955020955674) (lf 882790748511567884) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8658002029) (lf 7674674271766769500168) (lf 8658002029) (lf 8658002029))) (node (node (lf 6510092319) (lf 819754099167117364) (lf 6510092319) (lf 6510092319)) (node (lf 2056383) (lf 1080969471201902632) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 1130511268676403222) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 6789194530728616263694) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 8707800042780114944038) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 1144046259834699888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115943859833552900) (lf 1080962874132201524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826572574827) (lf 1130511270958104632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828892453707914) (lf 3539327) (lf 9076897092324469669996) (lf 918828892453707914)) (node (lf 7583834161) (lf 9371864809538799108124) (lf 7583834161) (lf 7583834161)) (node (lf 16040730767) (lf 138001863180315) (lf 16040730767) (lf 16040730767)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 107214061027368) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 86867190546462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1153006726154289164) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 9445669789237164769288) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 29140078338053) (lf 878307492667850806) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 139646433230888) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 828752495148040219) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8560081965106489327636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 9076626843361478115376) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 85766739132444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 918834385984782390) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 1130512371275055172) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739465) (lf 864780749122306076) (lf 1006739465) (lf 1006739465)) (node (lf 12282388627) (lf 86867056066590) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1130500272620437512) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975031351) (lf 6051171642093026263048) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1515657) (lf 139646432772131) (lf 1515657) (lf 1515657)) (node (lf 35737953542185) (lf 1144001175227203614) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 17249067201) (lf 7674584201973245181964) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120682653817520134) (lf 105564055715904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 864785692898099244) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 1153059504323035172) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 9445480653445977653284) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 9445795912016963928112) (lf 11208302727)) (node (lf 97318524510375) (lf 6715398554930970476572) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710733) (lf 105558888316992) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722499121) (lf 1130517868967493702) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 401417) (lf 1144000075715338268) (lf 401417) (lf 401417)) (node (lf 93091568025196665124454420) (lf 7084333437505344225310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509764628) (lf 1130537656016338952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577798329) (lf 6494001586253917896712) (lf 16577798329) (lf 16577798329))) (node (node (lf 990895282651873428) (lf 1080958479508570156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 864790088797028392) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 1130512368053829652) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761))) (node (node (lf 57727649128487) (lf 112155823800387) (lf 57727649128487) (lf 57727649128487)) (node (lf 8657575999) (lf 819750796135940142) (lf 8657575999) (lf 8657575999)) (node (lf 13282128667113555558440) (lf 1130533259983028262) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 9445561718239270469668) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 9076590809066900946982) (lf 1138823)) (node (lf 11611234443) (lf 131952334995542) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 819754093999734836) (lf 614467) (lf 614467)) (node (lf 132507057873101) (lf 1130533260654116912) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020136461) (lf 3391869) (lf 9445669822222513602628) (lf 3020136461)) (node (lf 62125695688749) (lf 8855256896282189807644) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 112156629188684) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1130538760359821392) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626131) (lf 89620801650718) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 819742000042917918) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 936833944040112140) (lf 2056413) (lf 2056413)) (node (lf 1711438234930479164) (lf 9445561702846107680776) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 794689) (lf 878307492533633076) (lf 794689) (lf 794689)) (node (lf 1400987) (lf 5771952168) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 1062934734277804054) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 9445561706144642564110) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8707908129171172032550) (lf 4630618117)) (node (lf 97318390292645) (lf 6641539521041959993372) (lf 97318390292645) (lf 97318390292645)) (node (lf 125357547602052) (lf 1144013269855010868) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503521126143666995246) (lf 1130517868027969592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2080497675) (lf 711654507528044572) (lf 2080497675) (lf 2080497675)) (node (lf 132504104607919) (lf 1144000075715477532) (lf 132504104607919) (lf 132504104607919)) (node (lf 999913480043151502) (lf 698134917183275016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679253) (lf 1130537662861443182) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159239) (lf 107215269134376) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 918821191174160414) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 747682759824424974) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 9076842994153359736840) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274414894044026257412) (lf 100066497658934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 783720899605282860) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 891802896575283236) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 7674584207470803320854) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 8560172052492199690288) (lf 1006706695)) (node (lf 1433647) (lf 1080949679992406044) (lf 1433647) (lf 1433647)) (node (lf 12101424440460528091144) (lf 100062001283126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856946281) (lf 1044942872669356059) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122889) (lf 918841536836894748) (lf 122889) (lf 122889)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 1130511267736879112) (lf 16174948557) (lf 16174948557)) (node (lf 16577880247) (lf 7305550239107557474312) (lf 16577880247) (lf 16577880247))) (node (node (lf 221203) (lf 878297596391964716) (lf 221203) (lf 221203)) (node (lf 1405158271937331240) (lf 94562832187432) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 17114587295) (lf 1130534357884059662) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 8707610877302113878028) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298439) (lf 105559559266368) (lf 127005875298439) (lf 127005875298439)) (node (lf 8523341855) (lf 1144008871808401452) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 828753594659684379) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 7674638258362913259556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 9445831940813982957616) (lf 13355835527)) (node (lf 97318524477583) (lf 783712102841171996) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 1080969471202082880) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991730552880) (lf 1130533262130511942) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10035389090457404407816) (lf 774708756708950046) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 103916265447589) (lf 783713202352799774) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672326) (lf 1130481581190922252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985273) (lf 8707610875103090622472) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080563215) (lf 810743601377476654) (lf 2080563215) (lf 2080563215)) (node (lf 516139) (lf 98961818288168) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8707800028486463782924) (lf 3326217) (lf 3326217))) (node (node (lf 31339370061861) (lf 112163273048140) (lf 31339370061861) (lf 31339370061861)) (node (lf 96718788228421268288241712) (lf 864786791738638382) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145189) (lf 1130537658029604902) (lf 16175145189) (lf 16175145189)) (node (lf 3375425) (lf 8707800041680603316260) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 9003056033251550101540) (lf 286725)) (node (lf 57727112224777) (lf 5772050499) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728441) (lf 95663954657326) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 828759098861748272) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899282953) (lf 3195253) (lf 8707800052675719594040) (lf 4899282953)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 112156629106760) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363561) (lf 1153030364848504859) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 7084360459103108497438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 747674506507804684) (lf 761939) (lf 761939)) (node (lf 17248886969) (lf 7674638242969750470664) (lf 17248886969) (lf 17248886969))) (node (node (lf 999903581552459918) (lf 878307492130979886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 100060390408232) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1130538756333289492) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 9076861010750892507148) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3457357) (lf 8707691956389057855526) (lf 1335435)) (node (lf 1417261) (lf 131952334995552) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 864790090273521716) (lf 1728707) (lf 1728707)) (node (lf 1080994218402152652) (lf 1107982275759226928) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95118293049477) (lf 3539325) (lf 9076861042636729712710) (lf 95118293049477)) (node (lf 7583703087) (lf 864776896133988380) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 131948912312404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014928) (lf 1130534363923857512) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 810733704834072708) (lf 1144003926154002462) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 864777995511398430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 1130533258238197772) (lf 1826971) (lf 1826971)) (node (lf 70927023792239) (lf 8781532959386884407304) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 417827) (lf 98966986031156) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 112156629106728) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 1153059503383511062) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 9076861011850404134926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 9445831935316424818726) (lf 10000343173)) (node (lf 130304007577765) (lf 711654509474201628) (lf 130304007577765) (lf 130304007577765)) (node (lf 126457193447558) (lf 7527136373262611120182) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203907735727) (lf 1130534360702631992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480971) (lf 878296495806578716) (lf 10671480971) (lf 10671480971)) (node (lf 131954281685166) (lf 1144000075715575836) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1153059509825962102) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237141) (lf 112163272884264) (lf 1237141) (lf 1237141)) (node (lf 9076626847213796245654) (lf 86867861733406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 1130504671069667342) (lf 761885) (lf 761885)) (node (lf 8658083905) (lf 7674485122781442850828) (lf 8658083905) (lf 8658083905))) (node (node (lf 1026919682631049378) (lf 107215269199936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 864795044384964764) (lf 810742497369554988) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986864231) (lf 1062939682415673380) (lf 7986864231) (lf 7986864231)) (node (lf 3506477) (lf 9076861016248450646038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 9076734929752535203888) (lf 2617368583)) (node (lf 61026049810471) (lf 7084324429206577840156) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 105559559307328) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913489) (lf 1071964473856475204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219407) (lf 89620667432988) (lf 5436219407) (lf 5436219407)) (node (lf 31339638464533) (lf 774706002963824670) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 1044920334828765192) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001717) (lf 6493992579054663139336) (lf 17249001717) (lf 17249001717))) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 819750793317302312) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1130494775867523092) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 8707655913298387664908) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 1144019866924638272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 94564443144236) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 1130511269750145062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 9076590807967389319204) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 9445795905419894161444) (lf 548883)) (node (lf 57728185999369) (lf 13087014996) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933595545776) (lf 8855355985369596788782) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742797) (lf 891809493645049904) (lf 7315742797) (lf 7315742797))) (node (node (lf 1006739467) (lf 3252619) (lf 9076861034940148318264) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 810733701276532764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 6443155528) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303419363505) (lf 1062963871671484496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 810734800788160542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1130500272888872972) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 9002803816279254106120) (lf 2089211) (lf 2089211))) (node (node (lf 6509813789) (lf 1080959579020197934) (lf 6509813789) (lf 6509813789)) (node (lf 1564851) (lf 100062001020968) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 1130500273559961622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 6789140487533087719438) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 139646433230915) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943860034904130) (lf 98961684234292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1067481769849749676) (lf 1153059505128341552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 3441023) (lf 9076861061328427384936) (lf 774704907278172292)) (node (lf 7583703085) (lf 85768350007324) (lf 7583703085) (lf 7583703085)) (node (lf 14027382927) (lf 1144046255204073558) (lf 14027382927) (lf 14027382927)) (node (lf 9445818463007429755056) (lf 1071986464089030764) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47832447049751) (lf 94568939094056) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 9371810767442782191646) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1098963530625744908) (lf 2056395) (lf 2056395)) (node (lf 14093889002893308969022) (lf 8781541966586139164680) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 6443155496) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 792723697592205339) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 7674593213570546450452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8560118009296671146032) (lf 11074117765)) (node (lf 130303739076749) (lf 810733698323644444) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 100061330079798) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 1153059505665212472) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 819741997224230942) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 747682759421771784) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975260727) (lf 7674476113383164837896) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416360585) (lf 131948911853603) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558581) (lf 1080950779504410654) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 936833944174329870) (lf 8523620447) (lf 8523620447)) (node (lf 8657969217) (lf 6493929530858903093260) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 105564055699520) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8855256905078282829868) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 1107975678689460260) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 8560036937906308562980) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 9445777897618454413360) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 774704904257503260) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388921925) (lf 918839883542921280) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 1130538759554515012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 401421) (lf 1080949679992627228) (lf 401421) (lf 401421)) (node (lf 93089501971846011145191444) (lf 9371720695450234617886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 1071941932593037320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105591) (lf 8707601867903835865096) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 94568939520044) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526453) (lf 95663954444328) (lf 12953526453) (lf 12953526453)) (node (lf 942187) (lf 1130504671472320532) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 9002839847275296391180) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 13087014984) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325167) (lf 7084360467899201519662) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040712) (lf 1044926383417786406) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 8707691955289546227748) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 7674638259462424887334) (lf 1204357)) (node (lf 3154485291) (lf 10939531350) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 1080959575597514798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129722466349) (lf 1044931880975925296) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 8560181070686570725444) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 819740899725983772) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306960662733) (lf 1144046255204073544) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856689) (lf 1098992666072973339) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836931262867980292) (lf 89620801552414) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796951) (lf 819741998432305182) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827037) (lf 1130511268005314572) (lf 1827037) (lf 1827037)) (node (lf 7852630109) (lf 8560117987306438590472) (lf 7852630109) (lf 7852630109))) (node (node (lf 532509) (lf 878301994975412276) (lf 532509) (lf 532509)) (node (lf 1466539) (lf 1144019866924613672) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7674638246268285353998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 8781587019075087368230) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 711654505716105244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125358017388738) (lf 918833286473154612) (lf 125358017388738) (lf 125358017388738)) (node (lf 69826572574823) (lf 891813891691561016) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 105564055560256) (lf 9445840980998586548332) (lf 7527046286980775231620)) (node (lf 91882494649641645491191848) (lf 85767679016988) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16040681615) (lf 138002668584987) (lf 16040681615) (lf 16040681615)) (node (lf 16309182643) (lf 1108015261108060268) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 98966985670696) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 86867861635102) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 1153059502712422412) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8707908112678497615880) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 100066497462326) (lf 55528894341157) (lf 55528894341157)) (node (lf 499757) (lf 1144046255204073512) (lf 499757) (lf 499757)) (node (lf 16443547813) (lf 828752501791981604) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9003056024455457079316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 9445561724836340236336) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 918820090991149084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 8855355989767643299894) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 936856480001851419) (lf 17114718383) (lf 17114718383))) (node (node (lf 122893) (lf 864776894858919964) (lf 122893) (lf 122893)) (node (lf 16308953267) (lf 86867190284318) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 828747552714588168) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 6124958618387998687240) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101165137297544) (lf 139648916504616) (lf 101165137297544) (lf 101165137297544)) (node (lf 11511056563710617616424) (lf 9372026940224896368670) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8523603999) (lf 1062934733740933134) (lf 8523603999) (lf 8523603999)) (node (lf 141304358904001) (lf 6494001588452941152268) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811120685952352403462) (lf 105558888177728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 8855301941074556616748) (lf 8523341879) (lf 8523341879)) (node (lf 15638257863) (lf 792724797103849499) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 6789194542823244169252) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 9003083061446384140336) (lf 13355786375)) (node (lf 97318524510351) (lf 7084333436405832597532) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 105559559405632) (lf 51132727140421) (lf 51132727140421)) (node (lf 70926084153393) (lf 1044943975603830854) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 663561) (lf 1144021518205829148) (lf 663561) (lf 663561)) (node (lf 93091568025198314593222676) (lf 783713201413275678) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 1130538755527983112) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023609) (lf 6789149491433807593480) (lf 2023609) (lf 2023609))) (node (node (lf 990895282651873420) (lf 1080971124496269356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 98960878764072) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 936833944576983060) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 9076680866765797359628) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174537) (lf 112155958018115) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362543153) (lf 864786790799114286) (lf 4362543153) (lf 4362543153)) (node (lf 13282160193960348811304) (lf 1071947981182058534) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506491) (lf 7674728330355460833316) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 9445525690541763067942) (lf 1204359)) (node (lf 15772000427) (lf 131954482479190) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 819754094670823476) (lf 680003) (lf 680003)) (node (lf 132507057873069) (lf 1071953478740197424) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167620109) (lf 3416479) (lf 9076861041537218084932) (lf 5167620109)) (node (lf 35737416622121) (lf 9371765730346996776988) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 1080976068271931468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419314385) (lf 1153059507275825232) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537312389) (lf 86867861594142) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258023) (lf 8855256897381701435422) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 1130517865075179532) (lf 1810587) (lf 1810587)) (node (lf 1711438234930348092) (lf 7305793433487435923464) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1335331) (lf 98966985834548) (lf 1335331) (lf 1335331)) (node (lf 2056363) (lf 6443040808) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 1130533258909286422) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 7305793436785970806798) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 9445777892120896274470) (lf 2483200005)) (node (lf 97318390292621) (lf 7084261378811794538524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 98962489655348) (lf 1630279) (lf 1630279)) (node (lf 140203907735787) (lf 1044936279022436408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 878288799225069596) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607917) (lf 85768350122012) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074081079438) (lf 1130480481410842632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679221) (lf 1130538762373087342) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488007) (lf 4832165923) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 918821191845249054) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1130494775464869902) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 9445777875628221857800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499013) (lf 100062001127478) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 8855220876281263800364) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 1130512369127571492) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 6494001593950499291158) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 7674737344151785357360) (lf 1543577607)) (node (lf 61026184060971) (lf 1144000075715117084) (lf 61026184060971) (lf 61026184060971)) (node (lf 12101532526851584983048) (lf 1080963973643943990) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 70926084202605) (lf 1044942876092203076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3288457225) (lf 107212853379100) (lf 3288457225) (lf 3288457225)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 16107839692) (lf 891797947497889800) (lf 16107839692) (lf 16107839692)) (node (lf 17114783975) (lf 8559928836122088685576) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286299) (lf 810742501865848876) (lf 1286299) (lf 1286299)) (node (lf 1405158271937314856) (lf 918828887084204072) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8657838161) (lf 1130537656418992142) (lf 8657838161) (lf 8657838161)) (node (lf 3195139) (lf 9076545758776975998988) (lf 3195139) (lf 3195139))) (node (node (lf 819750800901554310) (lf 107215269396544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 918828887621337132) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 8560081973902582349860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 131403519221927) (lf 783712103512260636) (lf 131403519221927) (lf 131403519221927)) (node (lf 59929625468997) (lf 1144019866924793920) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 1130534361642156102) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1543675923) (lf 878296495940796446) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 783713203023888414) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 698139315498287116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007273) (lf 9445480638052814864392) (lf 2007273) (lf 2007273))) (node (node (lf 86441664369572064459407374) (lf 819750800632234030) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 98962489376808) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887)) (node (lf 3326223) (lf 9445669791436188024844) (lf 3326223) (lf 3326223))) (node (node (lf 26940786647049) (lf 1080976073842098252) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691389105) (lf 864786792409727022) (lf 106115691389105) (lf 106115691389105)) (node (lf 131957033582820) (lf 1107976778201088038) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 8781587017975575740452) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286727) (lf 3227973) (lf 9445777891021384646692) (lf 286727)) (node (lf 31339370061833) (lf 13086933076) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728433) (lf 1080959575597318190) (lf 141300197728433) (lf 141300197728433)) (node (lf 9224444023324234301610) (lf 1130504673351368752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205152082650513412) (lf 3277173) (lf 8781587028970692018232) (lf 9740205152082650513412)) (node (lf 7010555477762724118670) (lf 7527082315773431414812) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 1080976068271767624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192074449) (lf 1153059506604736582) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 878300893987373086) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 810734799177547806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 747682759690207244) (lf 761931) (lf 761931)) (node (lf 2105529) (lf 8560081958509419560968) (lf 2105529) (lf 2105529))) (node (node (lf 8191210140077751713934) (lf 95668451049518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 918834384642424872) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1153059503249293332) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 9445795892225754628108) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490125) (lf 9002839861568947552294) (lf 1597579)) (node (lf 24741897609229) (lf 131948912312387) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 864790090944610356) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152620) (lf 1130538758212337712) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112710479093893) (lf 3359103) (lf 9445777915210640457808) (lf 112710479093893)) (node (lf 3288703017) (lf 864776896805077020) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 139646433230932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014896) (lf 1130537662458789992) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 864777995645616158) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 69826975227999) (lf 7674737322161552801800) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351843) (lf 98962489499700) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 1080976068271767592) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 747687700647411739) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 6493992585651732906004) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 9445840942515679576102) (lf 11074084997)) (node (lf 103915728511117) (lf 8855148809891132719132) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 864791190456238134) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194287) (lf 1130537659237564472) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 131954281685164) (lf 9372026939125384740892) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615604) (lf 5460866824533992112136) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12416376969) (lf 6442778659) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1080950779504394270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 882790748645785614) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743073) (lf 8707502790911056789516) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1026915284114751620) (lf 918839888039215168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 1130533259848810532) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 6494001601647080685604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 9445669811227397324848) (lf 4764852231)) (node (lf 61026049777679) (lf 7527046286976412385308) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 1080969471201968192) (lf 1925323) (lf 1925323)) (node (lf 62129856913457) (lf 1130534361507938372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 106505) (lf 85768349966364) (lf 106505) (lf 106505)) (node (lf 64325255864357) (lf 774706003098042398) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1130531058946473992) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 6789140484234552836104) (lf 16577896681) (lf 16577896681))) (node (node (lf 1946329101) (lf 107213927022636) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 864786790262095912) (lf 12953526455) (lf 12953526455)) (node (lf 827459) (lf 792718756500865044) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 9002803818478277361676) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292319) (lf 1080958476085805100) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 9445525689442251440164) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 9445831934216913190948) (lf 77978150488493595035746308)) (node (lf 89462576903014139050622984) (lf 131952334995540) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231151800) (lf 95663954755630) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742765) (lf 1130512369932877872) (lf 7315742765) (lf 7315742765))) (node (node (lf 9597722763) (lf 3277175) (lf 9445795916415010439224) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8855247889082935050268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 131948912230472) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 1130533262801600592) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8855247890182446678046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 828747552983023628) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 7231952413996934955016) (lf 2056435) (lf 2056435))) (node (node (lf 532511) (lf 1144009973803499566) (lf 532511) (lf 532511)) (node (lf 1564843) (lf 105557948629032) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 828747553654112278) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 7674584203072756809742) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7674737338654227218470) (lf 1089541)) (node (lf 59926403915789) (lf 139651063988320) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 98961818452020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994217999302828) (lf 882806686598234139) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918820095354028164) (lf 3473791) (lf 9076870070726705397868) (lf 918820095354028164)) (node (lf 4362477609) (lf 1144000075715379228) (lf 4362477609) (lf 4362477609)) (node (lf 16040845521) (lf 1144046255204073568) (lf 16040845521) (lf 16040845521)) (node (lf 7986913395) (lf 1130534364192292972) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632915856606773254) (lf 107213926793256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 918821190503039006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 14093889002893308837950) (lf 8560226073697495678984) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 131948912230440) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 792723704772952100) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 6789194534027151147028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 8781478938181588418608) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 819740897712603164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 100062001168438) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 891820483057057819) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745353871) (lf 819740898585133084) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 864777994169024542) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 65428660084791) (lf 8707493781512778776584) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1220745) (lf 131952334995496) (lf 1220745) (lf 1220745)) (node (lf 31339772813353) (lf 1144001175227121694) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 1130517865209397262) (lf 6510338079) (lf 6510338079)) (node (lf 8657838145) (lf 6493992581253686394892) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724216359) (lf 105558753960000) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523358271) (lf 864785692092792876) (lf 8523358271) (lf 8523358271)) (node (lf 6912794663) (lf 1130538757407031332) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 8707610890496253411364) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 9371720694350722990108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 8855355995265201438784) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695729) (lf 1153059506470518852) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 663565) (lf 1080971123422527516) (lf 663565) (lf 663565)) (node (lf 93091568025198314593337380) (lf 6641611579735509680158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 1130534357481406472) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001657) (lf 9002749773083725561864) (lf 17249001657) (lf 17249001657))) (node (node (lf 846763051944411276) (lf 94564442988588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515701) (lf 1144009971319816232) (lf 1515701) (lf 1515701)) (node (lf 106994141370981130044981282) (lf 1130511268542185492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 9445561705045130936332) (lf 3514795) (lf 3514795))) (node (node (lf 31339370061863) (lf 131954482479176) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325151) (lf 810743596881182766) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040680) (lf 1130531060959739942) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 9002839860469435924516) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8560081975002093977638) (lf 1335429)) (node (lf 3020251147) (lf 6443155523) (lf 3020251147) (lf 3020251147)) (node (lf 565315) (lf 1144009971320225838) (lf 565315) (lf 565315)) (node (lf 7315497005) (lf 1130531061630828592) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3219847) (lf 8560226106682844512324) (lf 1155085)) (node (lf 35737416622125) (lf 819740899860201500) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 112156629172300) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 1098992668690514000) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537312403) (lf 86867056287774) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 819741999237611550) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 891797947766325260) (lf 1810643) (lf 1810643)) (node (lf 7852630077) (lf 8707691939896383438856) (lf 7852630077) (lf 7852630077))) (node (node (lf 794653) (lf 864790095440904244) (lf 794653) (lf 794653)) (node (lf 1466523) (lf 112155286896680) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1130517865746268182) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 8560081961807954444302) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 9076734924254977064998) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 6346391615862070296604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112163408068740) (lf 8855355988668131672116) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826572574767) (lf 1130512370469748792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707908) (lf 131954482479139) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 85768350105628) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 138004279394331) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 1130538762238869612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546503) (lf 100066497314856) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 1080950779504295966) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 698140415144149006) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 8781695088973470040072) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274378863047984037892) (lf 918834384642531382) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499741) (lf 7084333445201925619756) (lf 499741) (lf 499741)) (node (lf 15369543845) (lf 1130504672546062372) (lf 15369543845) (lf 15369543845)) (node (lf 3375401) (lf 9076861015148939018260) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7305793455477668479024) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 85767678656540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 100062001266742) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017710) (lf 936856485035114564) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288457229) (lf 878307490923020316) (lf 3288457229) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 86867861372958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965257) (lf 1130504670667014152) (lf 7583965257) (lf 7583965257)) (node (lf 13798700558169410289718) (lf 6493893499862860808200) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 139651063988264) (lf 237595) (lf 237595)) (node (lf 1405158271937331252) (lf 783720896249823272) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2089183) (lf 1130533258372415502) (lf 2089183) (lf 2089183)) (node (lf 17248952513) (lf 6789149493632830849036) (lf 17248952513) (lf 17248952513))) (node (node (lf 100617059360903) (lf 107215269314624) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 792724804284579878) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 7231916400593078714404) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 9076870037741356564528) (lf 10134610055)) (node (lf 131403519221931) (lf 7527055294175667142684) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1144019866924777536) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454063665) (lf 1130531063107223622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219401) (lf 89620801191966) (lf 5436219401) (lf 5436219401)) (node (lf 101716973740197) (lf 7527055295275178770462) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907527) (lf 1153059502443986952) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985321) (lf 7674593206973476683784) (lf 17248985321) (lf 17248985321))) (node (node (lf 8117414155484147122316) (lf 1144008874291871788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 918833285130780712) (lf 499739) (lf 499739)) (node (lf 1876163) (lf 1130517865612050452) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 7674737324360576057356) (lf 3260681) (lf 3260681))) (node (node (lf 57728185999399) (lf 112161125564492) (lf 57728185999399) (lf 57728185999399)) (node (lf 70922862534705) (lf 7527136368864564609070) (lf 70922862534705) (lf 70922862534705)) (node (lf 13282160193960214593576) (lf 1130534359494672422) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 7231952430489609371686) (lf 1335431)) (node (lf 11745452171) (lf 139646433148995) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 132507057823949) (lf 1130534360165761072) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 3441021) (lf 8560226107782356140102) (lf 5167751181)) (node (lf 3288719401) (lf 864776895194464284) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1144026463994642508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419314353) (lf 1062977065811017832) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147990677) (lf 107212987695134) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 9371765731446508404766) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1044920335097200652) (lf 1827027) (lf 1827027)) (node (lf 1711438234393477180) (lf 7674728314962298044424) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 303139) (lf 918833285130903604) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 131948912115752) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 1130534358420930582) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8560172033800502018062) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 9076861025044543668262) (lf 4630683653)) (node (lf 95119232770189) (lf 711654507863588892) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736542807803314182) (lf 1080962874132398132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175194347) (lf 1130531062167699512) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154370575) (lf 89620666974236) (lf 3154370575) (lf 3154370575)) (node (lf 105564995961004) (lf 1080949679992782876) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065159822) (lf 698136016694919176) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852433461) (lf 1153059509289091182) (lf 7852433461) (lf 7852433461))) (node (node (lf 819742003734659206) (lf 4832387112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 8855355976573503766558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 792718756098211854) (lf 761941) (lf 761941)) (node (lf 2105473) (lf 9076861008551869251592) (lf 2105473) (lf 2105473))) (node (node (lf 125906229502117) (lf 107214598307894) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 1130517866685792292) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 6789194535126662774806) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 8560181059691454447664) (lf 2617319431)) (node (lf 26941189316623) (lf 6420241642551826022428) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1144014369366655030) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 1130531062973005892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435940873) (lf 89620667351068) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864371) (lf 6715389548831227346974) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 8707502788712033533960) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302683) (lf 819749701120606252) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 94563771711528) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695248) (lf 1130538755930636302) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3219847) (lf 7305703363693911605260) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531652258) (lf 1080969474624847936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 918828888426643500) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 8707655926492527198244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 8560181064089500958776) (lf 13355901063)) (node (lf 105015240155279) (lf 8855220867485170778140) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 1080969471202164800) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 1098987168514752539) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 783715955963707422) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025317) (lf 8855220868584682405918) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 1130484879725854732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443580601) (lf 6789194527430081380360) (lf 16443580601) (lf 16443580601))) (node (node (lf 855771350710796430) (lf 819750794189783086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417819) (lf 1080962874132037672) (lf 417819) (lf 417819)) (node (lf 1892547) (lf 1071941933398343700) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 8707908114877520871436) (lf 3408145) (lf 3408145))) (node (node (lf 57727649128485) (lf 1144026466477916236) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744825) (lf 8855301942174068244526) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925227) (lf 1130538757541249062) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 9002947946860493013028) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548871) (lf 3293509) (lf 9003074047650059616292) (lf 548871)) (node (lf 57728186064937) (lf 10939531348) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197695665) (lf 1144009971320029230) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 882802294390292528) (lf 1941613) (lf 1941613))) (node (node (lf 9195012228) (lf 3309941) (lf 8707908139066776682552) (lf 9195012228)) (node (lf 8781505959783715651750) (lf 810733700471226396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 1144026463994478664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192074417) (lf 1044949473161969744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 810734799982854174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1130494775330652172) (lf 761883) (lf 761883)) (node (lf 1908921) (lf 8707655911099364409352) (lf 1908921) (lf 1908921))) (node (node (lf 253981) (lf 95668451147822) (lf 253981) (lf 253981)) (node (lf 1548443) (lf 100061195714600) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 1130494776001740822) (lf 1990851) (lf 1990851)) (node (lf 3211543) (lf 6124994650483552600078) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3162451) (lf 9076626837863919976486) (lf 1335443)) (node (lf 26941055082509) (lf 131954482479200) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 8855301945472603127860) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855504637150434525356) (lf 1153018270220419099) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 3383707) (lf 9076861048134287851600) (lf 112711552835717)) (node (lf 62125695672361) (lf 8855301932278463594524) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027415751) (lf 131948912312406) (lf 14027415751) (lf 14027415751)) (node (lf 8892402629997261095088) (lf 1130538761970434152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47830836371475) (lf 1144021518340046878) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407757334) (lf 864777996316704798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 8560181037701221892104) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1368227) (lf 107214464090164) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 1144026463994478632) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 747687708499165220) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 7674584206371291693076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 7231952435987167510576) (lf 13221568645)) (node (lf 130304007577741) (lf 9371657643955939688476) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718443) (lf 1107986673805738040) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 774706000279437342) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1130493675550572552) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 1237129) (lf 10939531304) (lf 1237129) (lf 1237129)) (node (lf 9076653868811560468630) (lf 1144001175227105310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832730268) (lf 1130511268139532302) (lf 14832730268) (lf 14832730268)) (node (lf 70927023611969) (lf 6789068428839538032652) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1026919682161262724) (lf 918839882200670272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 819749695819005996) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 1071946881670430756) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 6789149506826970382372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 8781695110963702595632) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 774704903452196892) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 918839882737614912) (lf 1663115) (lf 1663115)) (node (lf 70926084202545) (lf 1098986069003108379) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3288440841) (lf 107212853477404) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864341) (lf 774706003769131038) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879364) (lf 1062934733338279944) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663780156267462668) (lf 918828892922937388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515703) (lf 95662343831592) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 1130500273425743892) (lf 876647) (lf 876647)) (node (lf 3416479) (lf 9076590794773249785868) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174565) (lf 112155286896707) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325175) (lf 1080958476085887020) (lf 17114325175) (lf 17114325175)) (node (lf 57731139051561) (lf 936839992360697894) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211577) (lf 7674674287159932289060) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 9445840941416167948324) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 139646433132611) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231151792) (lf 1144009971320127534) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7584194637) (lf 936845489918836784) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3309943) (lf 9445804923614265196600) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 131948912312392) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 1071971070926241872) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122323) (lf 918821190502998046) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 1130504670935449612) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 7305739390291907379208) (lf 2056427) (lf 2056427))) (node (node (lf 794655) (lf 1144021519413788718) (lf 794655) (lf 794655)) (node (lf 1564827) (lf 105559559241768) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1130504671606538262) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 6789149494732342476814) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539285) (lf 8560226090190170095654) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 1144046257687216240) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 98962489540660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 882806692436803640) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3506559) (lf 9445804952201567518828) (lf 918828891447050372)) (node (lf 7583703081) (lf 918820092333621276) (lf 7583703081) (lf 7583703081)) (node (lf 14966988943) (lf 137997836312584) (lf 14966988943) (lf 14966988943)) (node (lf 16577880275) (lf 1099008061853302892) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 95668450738216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 86867056328734) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093889002892771967038) (lf 8707800026287440527368) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 499765) (lf 131948912312360) (lf 499765) (lf 499765)) (node (lf 15906676901) (lf 1130500274499485732) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 7231916391796985692180) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 9002839867066505691184) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 864776894657396764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1144014369366540342) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 891820488761327684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 878301993364799516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 86866250760222) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 792718755695558664) (lf 7583965261) (lf 7583965261)) (node (lf 69826975162423) (lf 9076428662987640897544) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1515669) (lf 131954482479144) (lf 1515669) (lf 1515669)) (node (lf 35737953558569) (lf 1080950779504492574) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523604055) (lf 1044920335231418382) (lf 8523604055) (lf 8523604055)) (node (lf 17249067249) (lf 6789140486433576091660) (lf 17249067249) (lf 17249067249))) (node (node (lf 88859811084653856798556166) (lf 107215269298240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 864785692227010604) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 1153011674963247140) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 9002758795676143108132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 9076861030542101807152) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 6641611578635998052380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186161) (lf 936857584546742342) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5436219405) (lf 1144003926019784732) (lf 5436219405) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 6715398556030482104350) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1098953083653939208) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023657) (lf 9445471630853560107016) (lf 2023657) (lf 2023657))) (node (node (lf 990878240020267148) (lf 107213927219244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581241) (lf 819754091852234792) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 891797948303196180) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 7674728317161321299980) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 139651063988296) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 819750795464851502) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 1062940781927301158) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 9076626836764408348708) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 9002803832771928522790) (lf 1597573)) (node (lf 11745468587) (lf 13087014998) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 110016382146554406048989228) (lf 1062946279485440048) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020005387) (lf 3375485) (lf 8707800059272789360708) (lf 3020005387)) (node (lf 3288719405) (lf 819740900531290140) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1144026463994544204) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 1130537660848177232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147925139) (lf 107212987596830) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 819741999371829278) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635)) (node (lf 1711438234930479196) (lf 9002839845076273135624) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 6510092317) (lf 864790088998453300) (lf 6510092317) (lf 6510092317)) (node (lf 2056371) (lf 5637734440) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8707655914397899292686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 9445669805729839185958) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 6420178592157042720796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026932878448541828) (lf 98962489638964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110621361578709332567834670) (lf 936849887965347896) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 1080949679992766492) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 140754333728795) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007157) (lf 1153059509154873452) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 105564055535656) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418967) (lf 1144001175227007006) (lf 135801968418967) (lf 135801968418967)) (node (lf 794717) (lf 1130485979371716622) (lf 794717) (lf 794717)) (node (lf 9445881521099733975230) (lf 9003056017858387312648) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414891845003001860) (lf 107214598209590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7527055302971760164908) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424553) (lf 6493992586751244533782) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3178857) (lf 7674728336952530599984) (lf 1105927)) (node (lf 8707709976289488437388) (lf 85768349745180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 1080963973643927606) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 1130517868833275972) (lf 1974385) (lf 1974385))) (node (node (lf 5435940877) (lf 107212853280796) (lf 5435940877) (lf 5435940877)) (node (lf 1482805) (lf 1144001175226744862) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 882790748243132424) (lf 7584096337) (lf 7584096337)) (node (lf 17114783987) (lf 7231763262812585050120) (lf 17114783987) (lf 17114783987))) (node (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 1405154423445291048) (lf 864785690750451752) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826975) (lf 1071941932995690510) (lf 1826975) (lf 1826975)) (node (lf 141304291786944) (lf 7674593209172499939340) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 127005875364007) (lf 105564055797824) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 94564443029548) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 1130500274633703462) (lf 16577847527) (lf 16577847527)) (node (lf 3522869) (lf 7305703376888051138596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 9445804919216218685488) (lf 11208351879)) (node (lf 105015240155303) (lf 783712102706954268) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 105559559422016) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991998988336) (lf 1062958374113345606) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 663601) (lf 107212987236382) (lf 663601) (lf 663601)) (node (lf 99517816152213) (lf 783713202218582046) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 8560036922513145774088) (lf 2105589) (lf 2105589))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 98961684070440) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 112156629106755) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575993) (lf 864786791604420654) (lf 8657575993) (lf 8657575993)) (node (lf 16175145191) (lf 1098969578946330662) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 7674674288259443916838) (lf 1597575)) (node (lf 15772016811) (lf 139651063988310) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 132507057823917) (lf 1098975076504469552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049483) (lf 3473789) (lf 8707800060372300988486) (lf 95118293049483)) (node (lf 62125695688745) (lf 7527136358968959959068) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 1130533264412213352) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147925125) (lf 1080953531370700830) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 864777994706092062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 1130531059214909452) (lf 1827019) (lf 1827019)) (node (lf 1711431637323710524) (lf 8560172030501967134728) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 319523) (lf 98961818411060) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 139646433034280) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 1107970730551590934) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 8560181040999756775438) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 9445795906519405789222) (lf 4630814725)) (node (lf 103915728511141) (lf 711654508668895260) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 1144013269855109172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 1062950677531951160) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448981879698046982) (lf 107212853018652) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131953275027628) (lf 1144000075715493916) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071978771065127054) (lf 1130481580922486792) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13724904574675183108148) (lf 1130538762775740532) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659209) (lf 13086818344) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 9371864810638310735902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130500273023090702) (lf 6241820701) (lf 6241820701)) (node (lf 8658083953) (lf 6051171644292049518604) (lf 8658083953) (lf 8658083953))) (node (node (lf 125905692565637) (lf 1080963977066709046) (lf 125905692565637) (lf 125905692565637)) (node (lf 12685058205) (lf 7527082324569524437036) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 1044925283906158628) (lf 7047274567) (lf 7047274567)) (node (lf 3440941) (lf 9076590800270807924758) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 8560226095687728234544) (lf 4764803079)) (node (lf 61026184060967) (lf 6641602571436743295004) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 1080963973644025910) (lf 1679563) (lf 1679563)) (node (lf 62129856946225) (lf 1062957274601717828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 401423) (lf 85767678877724) (lf 401423) (lf 401423)) (node (lf 29140480991253) (lf 7084324430306089467934) (lf 29140480991253) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 936833943771676680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 94564442800168) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 1153059502846640142) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7674638245168773726220) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 1080969471201927232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575583) (lf 94564443127852) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 882796790993436699) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 8781442902787499622436) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 9002902921859335503928) (lf 13356032135)) (node (lf 131403519221903) (lf 9371729701549977747484) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 1144019866924875840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363565) (lf 1130537660177088582) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 82814444134824463330082835) (lf 878297595452440606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 9371729702649489375262) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 738675560435449868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007225) (lf 7231916385199915925512) (lf 2007225) (lf 2007225))) (node (node (lf 999886538786652302) (lf 878301994572759086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 1144013269854748712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 9076842996352382992396) (lf 3457297) (lf 3457297))) (node (node (lf 31338833158153) (lf 1144026463994478659) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744817) (lf 9371810776238875213870) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 1153012774474874918) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9076734923155465437220) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c00f90d8a387015c7f991c31dce00d422a80d91f1a01dc03c8fc91e863fd40fb91e7242108ee122823b073d485e88a880ca3ab067c18a81f5025a47540e8521590821ec28e1c0571ff23fcc0398ff500e23d0c0378fb91f92470c0fa8fe7088e105437987051ffe40048f586692413204c90485eaa427147c24d51c3888e470c908c4470be1483e00780190b1e3fe42c982471fe61264057520d8b1e17c2905d2070be14826420885ea40f45d442b4169848a05a48de520584be073a901c047010d48068f591ed025d47fe2d89180a3fb107486c51fb8b7a1ab436a84f71fea47e620f91f780fe47d62f08442a3e70c748ec51f18fee21842f651ef806600bc7a851ed861a20428f5c5c909ee10fa8f4d1c500be479e42f91e5810a478e4208776a3c317741a2c07308850d0e1a1838b0689477e02091b2a2cb06748b251d9833e47628eec19f062e07d40e8918d0be5476e2c3857b088547662e0806703a1475e0cf80fb062a074409791d58f5e0c36439878886130c341c18308a22701fc88951d38aaa1904399511987d644628e8c74d0e862ec28e7c019015d1d8e36e8762a39b16f42c886ad0bd6215c44988890da5472e0d2804b038118b622f84b88c5318b42b88628a393150404e85050c2a08d48e3c89f0f8321fc3e051c58b7e17c28e1c8571126202e405919aa383084c13651bf8b6a07228dec08d015546ee061802aa37302747bc51b78c224322842c56f0ae21952840d081210a196484151a78a4212e2868d0d104d940b60358f938be21d663ac88569e8716fc2e0902c836b067401b822d03693d067a091a71e8603ac7c951b5811a033a8d9c08d015d46c687e839f0d620b52083c15d020e14ba0f1c5df03c546be2898517096d06062ab81808feb0dfc3ff87f4a35b0c8c8d5c8ab0fbb22443ee418387d2060a0b9c15b02e546a61ee8654a34f037c0698f5ea34b023405651a382c2056c0564f4181c203b407b8f40843306a410c802aa3430c5c0e8519f87ba10223acc759101610f28cec01d0b15466e2e6843d882e10f28ccc41700d610fa8cbc2cb073d46560d385db0b15464e2ed807103bd1f3e44587cea32317bc8c7c1cf231b435442b518b88ae112c66e4d7f9c8a0b8c6bf518980da12e28c3c4e7230b2274416c8911059460e32980cf0971460620e8047087145fe2c5870d0d5e14ba8becac1030e2d3a8bdc3c907f145e629b8716885b105421651778f3e45d6449880aa2e7146c296849ca2e30c5c5c1516f833a06d28b6c0e501e603c47af516b80fe12e28b4c4150b261144216516788be12728b2c2e30b2a00ec0db5163833e019c18a81cf22c30d5c3d588930fc902d62ac83ed0e7102c605880110169436e1f290da8a0b0ecc30a871c891305740c0448389061414244515f8a82183c864515d87c21ce28add15b18fe1cfc63e515b8e961d0c656515988ca1c3c2aa86470e720e343024413834a01142d982fd038d104620983810821455e02884348ebb00343ae875aa2ab1c2c36b87370a3a1ad28a9d0c11085440615a9100a2a30fac39d514f8b5217ea8a6c6650b7617ca8a5c595036945260d381de8f07069c3c15147883e110a8a2c2792287069c2f081de8f070cbc0f0476387ce442a089c7a702261d8c3c151418baa078289fc1a70baa077a3afc7e50fd21d643af888910ba1b542b185f0a27b0b4c1cf513b85960cfa89cc7a10fcd1cee385873aa26f21cc3f45135834e076a899c41d034a014c015513190ae21b6449886c910f1d8c4434d579ab2355c297512f8f422162896c5b500a610da895c841100d1ea634f82c28f4322543d047658eca1ea2049c161012544a613b8271073d41d62dd85bd20e9449e25584a9051544960ba91238a320e7a890c70b03c6176c2ef873aa23f069c0f1511d819a0a2a88dce0f0956382a0c1c55702ba03340c1511182b6444288cc70b0aaa194c39c5117834e17840f1510f87721032433c15b221d1f5e44588668edf1dbc3eb5115912a200a889c5e103c120de433888b100920c645388308f7b226c3de4835909620da3b4c769106944462a2910f877605ca886c80710821e9a3c9c5450f251e3e3ea88910f1d42ee2b690bb1001442e3858734800f001c0008593085a17c4884c803112a2162883c6010c4921f643e8676a20b1f54448889c9133085c1434767913218443b3887b0cf5229633c887d914a229c43c476b8ed621f2876c3b121d9440e8608896a2030ee420450bf86d242fa87fc0a502e543f60d481ab073d43ee10b8252a1bf0f1c86f478d91361e3287cd0e507f1041e08381808fa7226c3e950f78842108c29750f589ba13aa879c4dd09f943c605381bb04a9431e863867aa1df184411a50ed8a8643ae308871ca1d30b2c873c217077a0e7a872d0c50ff5438e51e8b0521c30efc08e8170a1bf0b2419150dd8a861c6a86dc15d026e060286cc5b10871435e3cf90d591261eaa869c8b107f21ff63b787fc909b1d64426856ca1a31cbc867c8ad0f9721fc3e550cd84da21e43e2c8a70f890406080802aa19705740c150c98cee1c74863c87b218b226c44c4795914e1e52861c8af0f3b212c3ce50c1914e229285fc3b7081142f62b688572177224c42650b9914a229c3fc479382b602a41e081728edb1db43c9417182b605c285bc605073214ba85ac465096d) (ReplayFast.packedGroup 6 0x3f2439a85fd05ae1b147fe482b908a1dde44d882a83c7483477381e322261ddc7dc814903c510be20a842e8eef078c13b91dd1f9217043bb8fff23e61ecc3fb88610be2164437f8ffc8eef1ddc90685dd23dd47763bb920d0bc247ba3bbc1e304ee1ddc42087b123ba3f248f986f31ffd47768fc920c83c7483420f8ee723ea09dc7f381e31ffe16f490691f70bc217647e48ffb0b96477433087b320021fdc43085f10b221bdc7fe41e3911e3f64773920f00ba016c02c8fc91f723e3413c81e2a41f48342ee91f7a3ee47be906841f111e3f647738277010a00d401891ef1fe63e9c8ab84430932483c40551f7a41a107c77391f723eb015c02e91f4a3ef483420f877710821ec48fb807d24863ffc2e591f5a3ea3f22921c5dd10a148f60cf81d0a3ef1ddc42087b1241a107c13b8fb9245a47dc7e4522d833e170492c520d9fea3b9c91688131082217c906925ca45b3b9c02f922ca41b09dc8e285931fe60134906523983b6176c13c84baa437067c91d82652435078e03d81a70676078a917c27b2479483620e82770b7e4714906858d248a3fe2916c277244f16fc21e4ff7834e3fda90ec0c500554816187831d24c63f228ebc19f2409444e02e9113034e3f22889c05d00b63f247dc8ff7865e444a7a1c5930b7619942f74dbd9ffa1bdc800488f81e23b9a446c5df2459222e88491c4910b194c8a848838cda17ba13bcff70e0e09da440c07d24b5214620f807d08850d1603391d684ef09dc7fb85d3083e0d144288fc91fce09dc7fb8ee7110201f47dc831511063ffc0f9805d0b961eac44987e506b21c0491748838dde3fda440cff724b609da432c30f24c5214613b8ff70ba61b4e20f807f088509de7fb8277244d110634385fa84ef09dc3698ee700e23f240378fb9062a3fd42e68057082e3fdc37786fb1ffe3ff427b86ad0daa110444646d384ee003c00f8ff5111e3fdc224921c8bfb0b9c39a44bf912a219213bcff70e0e09da1aac45f0a5d09de7f38ff51fee1bbc38086fb1ffe3ff42e486ad04ee3b9c1aa8fd924ca3e9c17387e71fe61afc4408893111212fc2ea85cf1f923fec18b9242897f1bec7fe82e71fea1bbc7ff85c9082e12fc7e4806b062e067c3778fff0df63ff4356859d0d7e22144408873112621443d788890ada074c92186d30bfa09647fd87210d0e195225fd2551e8612ee25d851f097d0d567fb86fb1ffa1c0480086ef1ffe0fd44418fc90baa0d52441c3f500d607b418b85cb0f56224c3f2835305ce49947d343559fee1bbc7ff86fb1ffa1ab40d381e124ca0c3c7d382e706aa1afc7f987e78b4e460235fc59d09ca1afa1aacff70df63ff49328fa705ce220c44a87e706a909de7fe8fff1fce223c7fb805f08923fcc2d3924b1f4e0c24173888b1fb21cd413b8fc88e6b07cc18b91610b9509de8008fff111e3fdc6de8f43227e3fec13b87230e6a020c5bf488b81ce48e47a8444190e620442204871911621c2936c22b0b3211f492f526b8c721ecc3fb8876a497169c9125239883a013421c47eb914e1fac1bf488fa472492c447526981b23b9a925c0731dce01e4925522187c21d4c207488f9fee48e4383888e985b0ef4185488f9fea223c0378c2d1f71223e7fa8ee71fce015c447807b1f9248840f99218911f3f9c20b80571f721bbc37d8fff1ffa172427b831923d61ab4447520189ee0c64900526789ca2dda8e1c06b2386488a91ccff724b648e2931c1a7222548e691c8ee71fee1c1c9315141834e4502931c14724c5470e8e187b2a4cb010c04352639f723fd4616cfe70dde1bec0a68fff1ffa0c247d384f705ce30b2918c41d0871200e401889500d648c23c2c8930f0948e691c8ff6a4b30c540e85247883a491a2b1c5650ac6157c27b91eb0632223e409888f0da9495e12c8638a433486404252398e0e48e2927cc450e96317a91cd2391fce07cc1028fc9249e3f62928c45f0979490e38086ef0df640047ff8ffd0e461ab43695239a47249449219226a4a3017402c92571f91490e9218ff524b202143bb88410f621bbc7ff85cb24a23f222e5c19f0b95490e02f86ef1ffe49447e4831724461eac44987712485498612f8b6ca4bf17fc30b50bb8bfe42ea0c0c181236949760728f50a4b7174c8a35259883e00b401a921da43a3fca92bcf8d24ab09e489f52538afa15fc0155215882e0c748f59223242a204a928d239249f44fc926c279249703647c65249883e168c923c04d248b126421b5243a4420212920c41f0ba2110a91fc5c50c7148f67fd923b8b8a10f291cc0f11fb148de36b858aa46b155439d484f912a213c2b6488f9082223a443c1a703c1201e4438806a467224c4445231901a466a917c3f7200146860cf805d0b97172c8d0522d86620782915c415006a10ba912c41d244948a610f839ea44f1c1c7f3522580a210e2911c19f0b9a0742910c02d006a3fcc90fc41d243b169c21c521b902648540e752198ef2470e3fb881523353d0e13d913e9017470c4058f431dce01c47e481511fce07d48ff8ffd00e23f240378fb923ce05347d34f4381b2113c7c680791fe9202e02b921b1dce01cc0388ff51f923d0c40581f502a23f9a405d2191015486e02b80d91f1a01dc03c8fc91e863fd40fb8f92a433224c42b85f0a4230fb42ac8488a3e347c43d951e7862a0b9c8b091d8a1b3)) (q (ReplayFast.packedGroup 6 0x47ce42b91751f4d47be2df843d0b26482a8f6c559219547ae2c985f0a3d316442f8514b8072452a8f3c59d085d478612e81cea3bb011c2d38436a3b70eec0b851d987be05f28eac041010d43fe168810a9f9343fc7f48fc703e23f4a2fac54502dd17ce13d8fc88abf17d42af85f2a3a7215c2f551c980e6496a231c463012546fe6dc8dbb0a5d466e2ab817ea327168c8c8c67d0bf5463e8849156a31b46348ab5165a2ae164c01e8859222a10ba8aec06304ba17040e751578b2617ba8a7c5d9228d452e23b9168a25b44047d351218b2217d288bc5ad086d444e28e85250971440640a87b3039d43fe8778fdb03da3f2a877c1f5040e3f1286fc27b21bb176c8a450b78eaa1042800c7011fc93ffe2ab83ed21953ff62ab90ca914f1bd4208489b830e2aaa449c5e1228d22462e091d4911b113c8f4480b8b82202a441c58f110521fe2e0888c8bfb17042fe48558b8a486a39ac05d0e69158e034856290a70ecc8e4484b834e4482424c70f216d21061d990ee83c310740f044418b9e110241fc65f24d920f620b91ea907706748a548398a8a43fa0dcc19d037106de0ce81b682cf05540b3442b882a10aa218c41508611ffe1a590de82f7055c0bd41d3833e074a21fc417087d073e0cf81ce8fc71ffc3f147f190961fc2412c84b10911fde42588248ef71fdc3bd47798fee1de2006c8410019204e4208812904721fc411481b90fe206a3dcc87f0f711dfe43f877e8fab22443ea47b791221eda3f7c89b0fdd1d8644d8760903f226c40f47f3914e1fca07fc8a701fd1f6645387d889bf224c26f456d90aa15b2413c8530ad9144641e85108fe720e428847f1907e14423f7c83b0a21137e41384de86ff1fcc1bf47ed8fde0dfa3c0c7f106fd1d863f6837e81ff1e0407f400d8ec200327fdc5810c493fd6032923a9fcf01ac9114fd9834a46fa7e4c1a7232506d62cd81b49f731c2c8e94fa780d6466a7c6c20122c9312e20e915691130f7488048858e1645723c1c07b0f051ce62ea914e8217057c08546b58e1a1ad2110c1a904411cce38587328e6f1c2c39b46058e161ce20eec1a703b905b60ad816c82df056c0b7417582b605d20e4c1a50391071e0d281c6838706940e141c5834a071221ac41d08691386387860485ab06ac16a4423884613820e0c1a5038105fe0ae817e830b05740c2417d82ba05f2439c3b521b910de20e84368867107421947e98aaa22121acc07724a902d638580b484ef01fc88b4257883a44b20f0c491086d077e1c9838d067d076e015857d03bd0226098802a80c302240a3806083a317040cf81e103a101868008fe701120d647dc827703b601a40308ff51f1a17844328fd9040e12d47fd85bb0cca095c62590e91ffe17b442b885d112621cc44487e91ff9219603881a704f2077a12bcfb903b601a44328ff484a309441c282569dcf145c25e41db83b60d642f0808900e2451a432c86506b136f632286a686b340041ac47e58cb217aa3d5c51106fe3b9c41f43599f723f247f3831504ee07d48ec87ab11261f940448359029a3e9c1fb91e71b79202e0f8880aa00305440444ffda3f63ff40448277040e43a47ff83190dee40041fa8358a1d3107c8f04ff98a26145c25c4ff38b5a491a7a8c3e321d13b9e42587f29897022413b85910b263ff48ff8ff2912b01c421c47b38fee1eca441c2071105223e0fa922c83b7076c0a68088911b07c40cf914d04be463a430c45f094120460bb843d23da04b2405c19f04be19948c8475fa31a17ba0edc08902a2076a3acc5bf0eb1076e7f38fa704ee3fd404481db088e3fcc8ff8ffd028e3ee43af8fc90f1307d48f3475f8112011c3adc071010d076e04481db028e3ee22fec1f50b9607868c685f083b73f9c7d38ff5011203ec3ad8fff03b63f2403881e10bf9076e13b81f503b507867fa85df03c11d6e20b920083c3069c0f081df061e09e49178f8d102205e44398789025917f67f382771fb2081c1f9875b0bfa3ffa3adc5bf063213dc3af83588bfb09dc7f38fd9040e0fcc5c686eb0821159690385ee83b709dc90a91e71ffe1b9c7fe412f863213dc625408984ee3b9c044820b1fce04bc02f91131fe904be7738277011207dc7e4812f111e3f640d3807f0bc249340ef412f825e223c7ec82771dce02240fb8fc900f6069c1058fe7065e49340ed412f825e3ee22b0c55708be12da221c1a703c2077c1959128825f3b9c13b808904163f9c097814f1f4d04be13b8ee7011207dc7e4812f00ee49a47c6412f9dce03ec13b8ff5089e105c04481f71f92069c1058fe7111e3f6421c8fff23d613dc40888730f1204bc187923903c110e60d3888c81133b9c13b81e308aa113c7f98ff5083a47d421c814f087205247738fa700623ee407d82771dce078c2278ff508aa3fcc044807921b23e347fe85910bf9022613b8ee703c6113c7fa843908aa3fcc3798fff240a16f420e84430ade17842ec8fc91ff6067c8f987ad0f661ebc44a87f710e61d6c43088770f1204b40bb880b0bda15842b28639001a09641328089019e3e32405c2771dce11547f986591ff2491c92e45fd901603442d692471ea110e6773827703c611547f9841d0bfa014421c85ad0ade16342278ff51016110a2fec1e31dce09dc22a8ff3089e3fd47f3841d1f4e054c03e844323b615bc2ee85e11ffe) (q (ReplayFast.packedGroup 6 0x3cf401987b123c60214197832d21450cbe0458f3d24ea1124026909a865b022c79e84ab250109f612290a684930c545c14245811603cc79e40fba15a022c79e8eb51d66092400780fb215609f47c1804b201207a40fd81ff207a41bc84585d506b2110c7d18401048a40b434f82c484fb03ec855808b1e7a09f48378205065909f607d90ab01163cf413e87a88657022c0728f3c84fb022c79e8359228903ee007801101163cf40fb85bb04160824101903d211641bc8048053009e012c84d8fb51f06115413e90a301f63f0c197913504f2451207dc08b1e7a017c07d80d11f4609e489a80cf061e204213ec08b1e7a0cac8a24249849209f47c1514581a23e8a3d4d03d03e60cb6383908a865701e40458f3d03ee082481e914520dd09f60458f3d1d6a3acc07490a701a23e8c13e90ab03ee082c1048203207a422c837900900ee09e489a914906560cb42b781c7038a0be411c839e84fb022c79e8eb51d664a248378359207a07a40f99009211616a40e381c5047e08e417a839f04fa0fec3d4528981163cf475a8eb303de07ec81e900900ee4a4293ac08b1e7a113422492948493022c79e8249201207a481e81fb20de080c93a90aaa50303647d1527586b2485e7d191298116036479e502d81ba429a124c08b1e7a44a48458249207a07dc0f7902ca253022c79e8205041640b683790ab0ae3090494f424981163cf475a8eb3049241bc1048707215509261248241038a472c2b7857105ea110c894801903ba0884196839e8117022c940424985f20922447c477172915962b2843c8f4b11a421e921708590d4e21691090bdd022e045906f0f4a40f41a985cd0b8e428c85684b509523e8c07190a686a70d4c2c6888f2012167c2d0902c911f223c855808b20de1e9481e81ed008a051c0e38fc305ae0c547c987af0e024a921a9c88f2156022c83787a5207a07b40a38fc3062a3e4c3d687af0f4244dc93a9009008a16a40e3870105ae0d4c8595275911e42ac045906f0f4a40f40f69289213647fc92590b11f6a0b9c93a52898f4a40f444790ab011641bc0f6803f036e0b9437d90b0a4f700f417181b6a4eb00ec0db4f9380ce0c5491e488f811641bc3d2903d03da170444790a3251249d42f6885721aa3e4c03381471f8549d62c98591205b426c8ff90b09f2717048ae81cf1f46097c93a488f8f4a40f42e0808b20de07b40358f93213647fc8588591205a112c853927b111e01b486a8fa310ae17b432b84db092203547c1502d9f26426c8ff90b10b221e9481e85c1011641bc0f6902c9f271e9481e806b0b82022c83781ed0b26111c7c9518189d6217641685108f4b022c83787a52156081c42e807124ca3ed49568b73254215bc2f091812146111c84d52ad85ce0b8c8589009008a4aae2d981c6a54301c4443914907c6022c83787a52156081c42e8349028e0d041c183f308122dc23d2c071011641bc75a8eb32542175493287e720121bec4438fb5213607e42d0803f21620c3c17481b70e021e94952d0b3226e0d4e1fa835290bb4aac42e86fb2155217695591ff21360b5c1a4808b20de081c2c992a52146111c8e2885d226e022c83783f306b54aae1a492a9029a0c2294dc03f088e4a6c0db52a980e24a9e0228086a54b01c42f09263028e452416583e306814a8e1de90faa54301140389290a53f16a40e2529d8f4221642f7529b8f4221648e2529985c63e3494bd13906b54a2633a86652512429a124c24903814a56853909b0b4e0782949c4ab214d4a462ea85a9110e45240e38f5103894a3e2da81c6a51b0ee4204927f871a094a045c08b1f0649fc0698fa2a50f1a7c2fd408b811640f43c3c07123a91e162da81c48ebb09040e24113808a0702045c08b039649fc7d181512116051c7e1834302f20c548cd8b128117022c8048113213616840a8908b03ce05347da803d05c606dc3cf878524fe3e8c03181471f8605e418a812c811705347da8113213600f420a8151211649fc7d18063033e0114043814700e63f0c85180fb062a05e4223812d21561e1c2d4875d038a022c1208f8282274a1c853927f1f46044c80482570922034c7c14113829a3ed494390a702a2422c8ff90b105ce011c93f8fa300c600ec2cf81e7036e1e7c86a888f2156169c08981e11f05223e93d888f00de3f0a945c07324054a2625490aca50f49fc0708fa2a50b1e840db528380e6021a93fc06d24fe021c0229009250642ac1ac903d03ce4a02941c20125030544845527ba3fe49940a3927aa4ff01b493f9203213549fe93e802d008a010c02090091f6a3e0c2d0811382a2051c8458fc305c6059407d8113036d49f60368086a4f73f0c7da8789216149e608e83bf24ef15140b85275896a42b2939c147091146362e0918c894b17040fb81ce893f127c28b84a4a4e31734035825f2259222e2c9888b229549be8b3845f0a2612da936c2830bb6447a86ec28321b9463e8c7914a825b03ec096526986c6102292ec7c10f0149661658302a4ab177c8a4524d843e162a923c51d0a4a12f2922d1090abd48ee085802aa47321642f5522fa41210f2916c5230a5a12e2911c2610c71486e2bc8622a42b44242f5520f87be103a906c47522d1482e12c82bea40b0f9c1cf5201880e0b128fdc5ad0c4547de2c7866b0bd546368ae8675231947d621e86630ac9) (ReplayFast.packedGroup 6 0x2b863ee87ec947b07341334501a6060d2497d8b1f0a021cf451e840d07c22cdc3a08b32947b4bec58f83bb25f1140659993030a022cd45988ae125f62c7c988829105722bcc5678195042628f442983bb165a1514871834d16261d548a25311869242da981c501166a4bec58f875525f62c7c2808b3516660dbc20882b915e62b3c0ca8a3d077610348a283e116262cdc0e68741205244d403880771e3203647cc52ada20a0bb2280d2fb163e0dbc280528d890a14242ae5081877604340b6450196622b8497d8b1f2102104439e928d262210241ee83e10a022cda946d2fb163e4204208873d16622b841db8b05159e0a9c9815081a1021d245995081a5f62c7c8408b3707c22b3c1488b3115c24a3420683b726062c12946d2fb163e4204946512987761032840c73f16622b8430883b322524be444f876b0f824bec58f8b3115c20a44567873f260618441d98163255a08dc840854521c5420657086110cae0ecc5968629099e457c33d862f0bca080426d9080a60718441d981af219228f4894889f0f8208dc956c095013a444459651298e3a14dc59950c98c220ecc8768099260514065988ae115e6084c30883b30c6a4ab489485010e3a432444b80e10f8a09b2894c6350e5e21f445680e122514c46148829908120f74579530f87ba0ae4207530d84260a6411a530b8c2a150438f53098a821412983c45f09354c163ea87bea607471c11b530185924bfe35e92a48ec71d3c32187628c3f20b4275461b8c3e186c2c552fd8d6e21ca966c3cd0e592cc659892cd25f706645994b31a59a2cc497cca3d032a2cca934c3db24d12cc69668b31163d4bde3aa92b8a5eb0ebc35e871aa56b49b427e52b390fa19dc28492b510f54a363a88b36a10718d48af4b318f262cb41dc8b3106d204740b68b33099a420c15d8241048e2cd495984db06121d2437b90a8a1070da4204841107161bdc96a4b31965e2c1435e928d160a1e4c5968b2f0a760ee41d792f511422cc44128b33099a0dbc97b82bb0482091c95984db00c20b8c84152f7881210441f0873d166e152c2ae52218576488297ac36f25e92cc629d8b30a5eb1c7c38d92b30e7a0aec208528d960a1e4c5968b2f0a760ee40b6810d029e0ebc35e8b310e3e181c95982bb25192cc644e882d09d6137459852f38c6a1cba978c51f09414bbe2d69230a5db43e438d52cd831a4b32975c3f921ca1c72966d2cd25cd11fe90b847ea5d346ac39652e7831e318a952c3af254a1c6a972c7dd0f314b8e2ed81dca5c3430439752df83d2405296ec36f08114b4e18f817904cd4b3696692d325b70f843a892d987724b5e1b7840ca5a7063c64852cda59a0dbc44492d29137063c44d52d38e7e4b4a96ac11d060d4b4e2a983d9030e063c5558c030f2618d41518c8325a3133c95b529387720ad494952cf839a0c82966c18f191e4b2e15d92c98eaa4b1e1b78410a58b01dc01552c38c6a21f2960c4cf22bd4afe3e587dea57b228495dc8250ab94ae61b58410a56f183c43ec87d0e5d4ad640f8484a5672cd43078b2ca5630b240e68781255f1f2c13452ad87ae0f6457952a5a20a0bba950c393049d4a5641684e6a5270f7420752918da21cb2944c2c90fd54a060888166a4eb17540ee526d906a22ba90bc7f71141480602781c0a3eb0f640bd872d024a1b1c1a051e78b52070a8ebc1c3038215bc0079148a28b0f6c1b1840ca27301140e247a988860b943d451298f9609b2080c075020143762e681ce8f5713743d550b380ee49b2858c3cf215b09b43e5878084fb17042ca86750bdd022e0459217096209f2855c4e523cd429e03b90dca147478c42f909b8b8217c2845c31502f22b2a837c7eb0f7608d281ec6850bf5402602581c49f871fac44b87189f6b16cc0e14fa38b9e17ea79ec5a70bf503ee2da80fa8ee3013c3b84779801e071a180c04f0b660c040e34603906613e2196c60304410cae01a8084848b16ec2f840fb80a648c2045c32b065a42ac0458f3d01f6115c22a90a721360134248843481f703ec85191291f460914949456584ca129207dc08b1e7a017c856832d215616ec07d8779005a01340258049213640247da85930aca03ec0458f3d00be479419690ab215a1984859866520de195c2c980fb0f4e49ec41d908b044648023bcd0ad01163cf402f832d215616ec21e8fc3214e022c79e805f01f620543bc808501163cf401980352012426c816c5b503c13f0e0458f3d00be42b419690ab01f63ad42c6859501ea40243ae906e9f0712bc2974eb58b7647d2196c08b1e7a0cb4078906e9d67169c0f0481180a247f20f0c04d03c11dd62e391d68ee316a42b8c2fb038d110e172844288c3168421644438b3e06da196c32d06570cac7c1435988c213821abc5d30bf50cbe1658340865b022c79e832d005a00cc2b89008865b09f434f844301f642b40458f3d06ae40f42e383590ee2021419790a30ba612ac2fd8fa30b520994804832d039d0d6685685c704fa110c07d90d522ea073c1328fa30956428c197843c86af1c1c845827d0d3e110c07d90ad01163cf42ea83591f46204404287710eea45d489b8ff52146498c39c85fb061e40242d2835705ca42c2408c5d5065e1ce42fd90a3201216342d2926321620c3c17281b70f5344e41ab444381163cf402e8059207a0d647d1432d8116)))) (q (q (ReplayFast.packedGroup 6 0x35f423e822b1a6305945324d2f9be644fc75049678a3614b40b0815f2266128c4ac8045070e0e6412985ff0cbe34bc6888cb90b32259c68291490b7217842ea8d151a3a112402f8209268e3ad468c496783de259a697c22b1a5e11f45db829d16b534be0738cd692cf097c2e3805d24d6073a4acc3870732094c9a791e1070e0e64129815f0a460e3c0b0935126b24d344b38959050e069c015841d26be4d2c9b08d250cbe25cc9a18d1d0d3634c430289770e461c4469786e51a554d860ad809b11854d7e9a6815b1186026c6904959a69a25620edc1a703b525664ac93550a5a057c291816126ae069c015935d883e13029adc261019e33da9a6d35b269a34829acd35123c20e1c1cc82530a5a057c1c7851b02c2128c20e802b034e0a1c9aa935712b24d6c9ac8d20a6b7089c1158dc2a6af4d5c130825d1be54d5e29685230a3614a469c825f1aad4d560b0815d019d4d468f083870732094c296815f071e146c0b0815d1c2e342470d8dad26a208b4251841d0056069c1438dd512b2099494ec0cf1a7947861c3839904a614b40af851b02c2478470b8d09253a36b411693510942128c20e802b034e37542bf8577125607ac81e8e12a6a336b4116815f02c2259c23e93551c0d4a761c3839904a64d3a8f0c3870732094c9a7838f070e0e64129929d26a20a148f0852d02be146c0b0935904564d5c4ac802b083a128c4b3847d1bc209746a253599a0a33dc67f825d045225629abd1e104560e1c1cc825323c24d441c7929d050a24ac94e852d02be146c0b093590456256414f934f26924d6c01589710d0a12849ab535b8a5a148c20f89730d0a12e29a7c15f02c24d3a9a8d1e1070e0e64129929d0a5a146c25884a126a24d5c9accd0503ca07c467f929f1a394d5e0af81610456259c9a584792266379c0f28060a6a312c40af816126a208ac4b3934b26ab107401593538aee10da9a8c4b102be05849a88cff0452259c9a5841d125600aa9a8c4b102be05840d2913300564d2c4a1534f838a06942ba802a92cf057c0b0896712d200aa9a5d34b08f211d4688534b9a3211f472a5349a69207f40f88da6a69336fc0f28deaa3c30e1c1cc8253253a057c0b08d211bde478401581a51b86089c0f2892aa3c30e1c1cc8253253a37bc690852d0a36107420f84a31cbe39dc01c85cd00d64d246e182270b4207944b4916f08ee1e7c74590d523c212c46a9529d8a5a057c28d8161034e00ac20e857509464a74690934b038a370a9a5c41d1cbe15d42ed822712d211dc745934b207a3a729a5c1fd12594a7628d852d083a128c20f934b0452166c4b4934f1a22345401f93511a3a19b42df844703fa4a7441d53518a3614b420e84a3045225a49a78d1108ea4d4468c534f8452107401b847d08f239549a78e5b26a31a143078972a69f08a420f841d1c9e166c33685bf03fa20ec3d088590bd94d2e2ba841d269e08ac4b4847d038a36da9a1c3870732094c69085e51a123494353934326954d3e0e28cfea6973494690858f070e0e641298d0902be0e3c0b08d05050e097c4ac822919fe0694899802b1a22107c68a806b088e202a4acc15f02c225644ab802aa687163c32b815f02c2069c015841d1a224d2c9a1934d845233fa9a5c1a702be05849a68209197201149a5534d82c2057c2dd81a7268e4d2e01593498aea07129a3c16102be44cc688802d008a32e422a85ef10be478c04280db00be33dc9a2c4ab1a294d0e20f8d15088e259251dc1991475187617e81c28c33186430e858aa68306a40d38284a67f15242a58c7aa67b0f9409b817c82770f9409d817ca677117c24d85b1102248c411bc0a502e908ce11b83730465494626c9250947706540c78a3aa5cf0654468509588be128a796d0951e5a112484e506d8c6a41b244dc89b0a02063497353398dba0f9c999c5550e6d441608e8308852b0e9414a933285e7441417953378b561894146c5810d890a26146838d05114c4e1df9312a66b01e48a345058a6a4af42825333842608d2641c64307d61812598d04f1f6a3f4a596c7d90fa1226e5988501165a226c1dd836f190610443aa818f191d320e641818f17ad320e6418095266605b2641c291266605c42a2818f191e2e6c64182b90eaa0ecc30a8c03228a0f5410980bd189a08d40e687bb0f8a099a999c11d031e0a446478b9b185e0ae43aa83ab180645141098c4d26630b240e6834d0f014cbe2ef81dca65b02540b6532b84260a5c4294c898d7a0bba596c50116620dbc44d83bb031e2f5c644861107660aac29e932b165a300c1ee840d0e7a1c745cd889f0f8208dc0d681af185e047437b8308965b0aac1d9861107aa084c05e930d0f761f043e2889f04da1c7431786350e7a2cb2995c095013a44446415329a61a09b4993c7c50f754c961ee912986de44a2991c3bb0e7a4b5a97cc55307b21b4497c5321876e2cda98fc07722694c769218893067d187e30f889ca63718d498cc3d90aa61cba98bc7d505d94c562338092a62704740b653118b5e0712982c5410e3941be109906e8d5f1abc2115303a38e1c7297dd1ab0e614be60958731218605ea969c7eb0f7608c2871c7bd10812cde1b5840c965b32442aa8884963f01ec89a42eb87560b241a681af05d64c1411b4b139fca41c4579c5af03851e061e881570fda1e043ee87cb25a5) (ReplayFast.packedGroup 6 0x16bc022802b038e22fc47b8189217e24e29accd191a62166c1cc8387049a0184113935902be0584495892d00554d660ad80431ae64d460b28a48a69b01149a7534b8876387a9a3c5a30c0219f431251938e0e464a9a2c70719a537866f384531bc1398e74784531cc54d0e33e8622a53b12ac6a7526b9c6611247175253850e4d5290dc5a3243617ea91fc02f006a34428c9c1fb040a36ca86bd0d7039d44ae66d844719ad3a86750845508ae3952750ccdf08a2335a69ac05900b6214469a4e298412157a698cd3101e2166a70fc52d0a4612da698c59b01d632e2313c06b101510fe02f843e8c3b381c6988e0e8b37166c70986271a1210c470f8ccf08ae113c707861d1c15387e0238e07088e114488d80d31a7936062c985951c0e014c6d64d7d8b7a17c2313c6270b36384c02a8d311c0e05840af8d7d0056107c7058447086135f62cd8d0907320e1c0d2824d1c2606946d681a71baa07ac0ad8c389a6316b4697c48f086d189e70780ed1a11166e684852d02be146c0b0859b0c4e00ac20e841f1c0e382c6978e0f093a11dc22289e89a5f166c5e080551a571a444fec5a30bf5189e02a85a307320e1c0d28585049a34ac1c38399034a09342c2859b00aa168c684852d0a460e3c28d8e0f2462381c24e84770c4e1a3c33e8e291c3618144fe87231c46490425b4d2b8d22189261cc92b013222f25e0c15f02c2494a5dbc723190d25662bc862a90eb17542fd459b8b3634241cc838f12b2173c2ea828710ea333c021886292b301542d18d0912b2010c66780e91c1e299634885fa92b301548c9859b10c7386c6b28e07070e148c1c783950df61c0437787071c3e38a43028e231c060c1c272872305ce30e22cdc0551a120e641c38053008e0934667859b10c521d60b0815d01a24a72435c31716dd21a60af838f072a057409e8149067d166e348848f0c5106d63838e0280ab25640da8d0900aa381c023859a90c703a470748498cb217b230ec4ab01a234f202ac1b51a12385c4ac8055045a36b4022859b81ca333a02ac51b0a5a109425181b51a12385c23e8959070e0e641298055008a013c667859b0c3a380c5ad820b0df6384a30ec59b0b8716cc30e459b9aca166c70f40558a3614b421284a3036a342470b847d12b20e1c1cc82530b8601540a78ccf1b5a11f470181ff16b5170e0ad8a65008605946b2443182ba226a0dac1b501d634820dac3870732094c4ac81b50b8603ac0168cb9008e01140218d11269a33fc4248d1d0df633ec67f8d11070e0e54695830b086121262cc866d03fa20ec3d387a1225621649068d190952345422385bf0bdd170e07381b50b86036c67b45c381ea12c468c459b89ca2f6a0dcc6c1060d06d64ac8015002e0e1c1cc82530a5a148c1c7851b0a5221240da82870b3606e40fd8209040a218c1ca852919fe347468685a90baa10e42e1486381ce06e237ec869225610b22e1c58b0c3a1ad20dcc59b07320e3c0da82870a36148c29685291092256400a8017072a06e42e18425176e07f40fc8ce319a617542d384390b161bf435a45c3837232e41c3839904a625640da88750cbe17fc12c8cd7107e218c436923f1d4106e64ac8047070e0e64129859b10ea06e45db81f902a238ba0dcc399071e06d44ac8045269a146c29680470946010c32f85ff0b360a1c12c802d070e094c2918529037233fc41f886310da03bc31c80610b8a449c8df41b98cbe07e40dc847d02a23432218c4e505d22f020dcc5990bfe056c532861710c621a4435886d22561d9431c8431037216e42e18111110e35a41988d8090eb14b40ad851b1a4a33ac11580470086128c7318d7d08fa34c22cdc1b512b200b443a8d2f176e08a42cd916f0f3e1e8c43687d724d633ac0238e62a4d72edc2cd822904b20e641c785ff0cbe18e430b85c51d42011c9a591271c9d3a861cc838f1972336c077912719bd34be1c3839904a609641c7828b0a5a146c21284a31a5e3a842ff865f24d632e4077883f19be218c893886d247e336a935c04523c303ac67f4ea199d601146e34d2f8b3200b4114916f0f3e1e8c43687d71a5e47846924d2f8b3210942ff865f0c7220fc30b85c5268a4d2a5dbcbb700a6011c6624bb799ae01146db4875836a25640168875269a2edc2cd916f0f3e21b41cc838f04b203d40738d191a4a449c2ff865f0c72171468a487587320e3c0da828b04b2057c0b0913301ea039c68c8d251a5e449c2ff865f1a2a171402f8639087a204c43a4d2f9a2211246974db989563a3a697cd111a2a114c2558d18976f039c67f49679b6e11246dc41b592ce06d40b0815d01aa2edc0678cbc976f039c4b3c1b5070e0e64129895912ce34bc9a68cff197207ec1c3839904a605840ae935b16a906d61c3839904a625644b38d2f269a06d40ad815d26aa33dc1308a5d030e2b620dac51b0a5a256402384a3070e0e6412989671a5e4d340b0815d176e3a840da87a30fae20fc06a80cf1a893a8602391e11b6d2ede0238ea11b6e11f45db4ea1808e07f40f28bb708fa396c89f8de0976f0a745db4d2fa69a14b428d8d251b8e3a8467580470946398c23e8b5b03fa07946974ea19a4a14b40ad851b03f629247508d7d00a2128c73191e188fa2d6a750c1651a49259e4ac83870732094c296815f02b6146c0b09133009e128c4b38e631a4a)) (q (ReplayFast.packedGroup 6 0x30ac73b85bf089e017c0688d531af3033c12c8279087a44046f74c2b808e339c5bb8d2101ae3a2c25580d11aa52dde2e38e9d01ae3a2c0ae88151cbe2ddc0208ce708aa226a5bbc5c71d3a035c7458b771cee12a475585bb083e205472f859302be056c0b080ab232200ac25582231bde06946a98dc300c6099401f81eb21ad2dde2e38e9d02ba2ddc44d4815809a20525bbc0d71d16113c2238ce71cbe010440ac4912345171e8f985c723aa339a2e3c0d71d1647cc7598e5f02ba171c6f7805d16ee30ac73b84490b9a3e9c56788150f66073c12c80bd236a354a615cdef16ee035c745839902be0e1c1c7839502c2107c25584a91aa63aac1478265125e00ac02580490df6370c6bc8eaf06160ba45b04b7783de07a470b8dc3009609049a745c781ae3a2c8f98eb31cbe0e641c3838f072a17548a485c7083e449c8c8869f009601242fd8dc31af21694757830b05d21394615808316ed171e06b8e8b23e63acc72f815d0b8e39da9a6c449087947ce69091f301ca339a8f9c0d71d16015434f852d0a361f9c25184da9e7b200c23045c78892226a06bc52d0a46130c2e384b91e7a035c690804d269a05840af841d00e600ac2bb9230a323057c0b081a700fe00aa79ec4c30a3614b424d85c71aa6035c69091a3008203746734d31a1be12f22e3cd311b86035c69084c30a5a146c0b0815d23e6385c8c8822326a201e479e80cf1cbe126c12c827f04f200fc2d091a31d5637bc02085c719ce07a402e90d7a1ae45ba9a8c4c323e6385c9a4806d269b03cc67353498a5a148c0b0815d019e09fc25b4f3d81ae3484026841d098647cc70b91911a62370c0af816102ba01e4067802b178209fc13c82b71d5637bc79e8e9d03d6198c4a651f39a62035c69084c307320e1c14891bf849e4646296815b0a36058405880ab009a126a698c0d71a42130c296815f0a3605840258d3122664642698cd31098614b429191bf09714786025815b02c247228dfc0d71a42012c0ad8161237e385c8e4c241015546fe03680f519cd464624d91a2a28702dc25c4d3180e601e467380dd1aa5035e06b80e919cd128613c807721be34c206bc0d71aa6130c296851b012a12841cc838702b6148c036914300aa09fc13c8def096e107c8df8e5f08ee38dc12a8dc32322079c0a88e3e9c6f057c0b08e36a37f01cc0239353268d46465ad809914a5450e0b0815d00da033a6cfc58f03ee17ba698c52d0a46347425b4d198bd644248a54cb98b361a640a88cb901e6039468c4cb999be03b465c4d2f8a860ed438e4d2582561b446cf4d1d80fe450a68acd151baa08246f54d1583de07dc7094c4f839a313a688c691096d34162e7919099ff0cf40f68cf7862a2d8a58bd12b19c529263f5884291b32c5c05e8bee8b3706242cd8d0901ca034c667806d1a79166e07880eb01be32e40368cf68313015469881890b3622fe2d680471a5d166e46c81890b360e641c3838f117e06940d3824d269224ac524822719fe4d54258828699ff069c682838f268233dc12e892e9493056c45e81a5013233fa45fcd310b3622fc02291e11a6222fc1c38399008a09346928a490086166c688822719f534466928387073234c445f8045049a34740c4859b02b605748df8d111136111c68a84ab01be33da524c15b02ba2b1c0c38a48a37f089c9a84d259a6222fc0228d1d0b3607f46928cfe917f23642cd815f02b605840ae802b0aea22fc15691bf11aa061c48651bf97820e1c1c790bf24d2071c4439348917f057447b815b030e22fa68ec8d91a3a3496075859a91b3062402a827d8a5a0e64291838f0b461a442fd85cf0baa174c1439355098106260c4827d1a3223642cd90a701aa352a528c44b08a2393a13ec59b01de166c0c488d9214e09f246cd1c90a5a146c6988189034e4d1c24e859b0732057c1c3815b02c223645288d191d0e387c20f802b008a093403081fd1492026c5ad4a519a6206240d3852d02be148c0b08a51008a3492528c59b1a6206248e481a7268e46fc016804301de3474688845114a146fe296815f0a460584692c02b11b7107c25b48d984464d3446d81a7268e236469284511a3a089c6df4d25834e4d1c46c815f02c24d2c8df841f005600b402180ef14a3056c67f8d1d1a4a33ec2d081fd0cea16ec8b28f4310b21e840db811114a147262968d310a46472425b48db9a32089c03048d991b234420c4d1f30312236c2cd8d7301de34528dfc52d0a46146c2948d15044e46fa8f9c8db0b3603bc8f9534782be058420e8047005547ce46d859b04fb038c67b4189870e0e640c4824d11b6166c02a80ef04f93a562228e5a84fb10ec29685231a0a33fc13e8d1d268e12da13ec1e5089647cc13e4d6f8b0a18aa46cc2271b6d0626698852d02be148c0b081a5008a00ac20f84b911b605840af91330a5a146c24e81a51a62011401581890b3601540778d111a0a11142e6806b02c201142d7815d019e096421e88150f66073c0f681c706da34320c4c41f1a620e1c0ad838f02ba3454727847711b224440b281891ade27240a584089c6f0694022802a9ae70e641c7816102ba033c25a828691b7379c68c8d310b36057c0ad816126b207c40f281ed1d0e018471b81a5226601143b88413005639546b98e9509ca059446d53599a6201540af815b071e05840ae9359034a) (q (ReplayFast.packedGroup 6 0x1e9442c885f222a1e848f18d31010a02c469a8223095620ec0304d8d896a12a46abce0f1a97036c6a548098952383a3d2c7a50cc63d0c69e47a5887602dc3318f432235198e29685230a3614a46dc8d5689331d942cd87a51b1a013406b805502b603d406e8e071a7a12d470d85bb0cc6455c42c91150f42126440480b09b1b1e942cd8d8d00aa056c0b080f50156202488684989b1b468c2cd47a58b36015407a87a49b0331246db47658b3603c43b24d3188d2334c6a747658eca382a24cc469092e126470791691c0d202606b80550446092c41d8dac8f4b056c0b08d308ecb017c02a815b02c234c406b805502b605843d280ad1c2e02ac23484991c1e088c1258e0722d236b4404876510751e962df80d702b6012c6d68d8d009a381c6c085bf0f4936360588223107645dc21e4d4f892e126472a4d31805a00d40198e071b5a126412580b29a2b11a4669c593085932e670984551c0d224e1328d3c900f123c12b40d780aa201c44980d719a631240c48d1500ee32e2669ccd31c26080c6d64cd3841207ec6df4cb99972035e44980d70b36333c6718c4903fa331265cc8931972082406d8d4e9973224c7098203197236b2449c8931973166c624c04b1d15224e06b8893199e331406b81f92689224e44991931b59224e0ff81fb036921960278814900f110402a44a1a256226a220c0d7070e0e544498807088216bc40a8243009e070c18386fb12ce1284432496792ce338c66581f519a5219629688930882205400785231a61110640380d7162e110466988651a82338a220c0d7100e2c5c2208d411891110606b8807162e35042204b179b4e331466581e719a5201e44980d7162e1c1c4034b178a5a146c40a82430096014c24e8cb90c51201e2968523100e128469885230a5a45ac403cb171b32338a35fc8070d7d259e6c689669b4f36cc0ff81f31b4d36ce6ed81e91b65312671d82031b6511061058440962f2c5c6f581e91b7d2c5e0fb82031b4d259e71d81f71bb5224e06b89671aa62c5c6718dc31892334c0fa88931995370e06b800f00fe20546cccccb03d63312624cd5301ae338c34c8399071e12a42558c4919960a3c0f582bf04863312624c36724c52c5e0ae80831135259e0ae889b01ae31246cc8b171b86259c93582030e0e39cc2248e5a962f057444d8c4901ae334c3838b171b87123c2d684329b331a6406b85af102a090c02981c3058a36649a28b169b330dac9354c498d32035c29683870a460e3c1a48c490b5e20541218053057e0b1420687010c4a18042608279162e363610581f31bd5312634c80d710ca11046a0921b091e259c0f381ff1995259e4b38cc490cb08041058cc48883338c0ff8dbe81af14b42918e33088201c42f988650bc2035c26048659c6611042f9852d0a46219462484c09a1b370c7434c4980e2224a220cd0d1c6636640a88523071e38fc72f85a30d2611044fe85d10e7631246f98dfb1b4e0e1c1c783950e021bec2068dff060a37dc1fb872305ca30a2624c38f0a4638cc6cc8d0d02a238fc72f85a308821a4c4fe85d10e760e5419f838703ce371c6e583170e0210346e783f70e463122686ce3302a205746868d41113601c40d39347112638ba6b4c279098135062d1869310e934367198d9902a20e1c1c78e3f1c761a4c73b8d411a1a0b14380840c9a1b01b40ae8161019e1a4c6ed815b071e0e5412388891a1a021c0218d6902ca28ec4fe85d1067e391c0a38d8d063a2a5a73bc1511c66056c0b080d31a1a010412380aa9c67054473b806d1c66380c06f8d409c6739dc038806d001e38cc2cd80e101be3a5670b8e0e9c6734e40f68d3c9c5f38ec71984471c5d3a2e2d7824b038939de8ea81889cbf36fc0f38dea9c7f38fc10081f51b4d38fe6d981eb1bb538de71b890d032622ea71bc187031a235270bc497234537be47181871231370e74a8e729b33011440a4d538d26168c1ab4d2182be05842c185850055339e036922c8af315e4312481584864c422e3c07701af09e49aa405580aa003c2e38e5f0862035c6a9807900da39dc673844f243e3a7206bc5c71cbe035c745881501a634826bcc1791591171e0ae889b00aa003c00f85c719ce115422480351d3a39dc8c8807d1bde36646bc8dc303d21c1c37d8e3f1d5e0c543d44d7980aa01e46a985d301ae3a2c5bb80db1c2d2dde2d492868b8f0154007852d07320e1c291806d00e201cc0378d531cee111c74e85c70b524a7c5bb8253185711042604b77a3c2037c70b45c79b3205e46f7838f072a05746e181511c7e0cf40f38315159501562e38e9d16ee348402a8c2b1cbe38dc6bc80d31aa535e606b8e8b02c2057425880cf09563aac13c8e770b7637bc223806b1af207dc0f58ce7008a370a71bcc2b1cbe2ddc02a85c71d3a035c745816102ba38dc25580cf1cee09e42df84471bde01ac6bc81f7010e339a71bcc2b1cbe2ddc69085c71d3a035c745839902be0e1c0b08431088e115473b8ce7083e12a40158e3704aa354c0d38def0732056c1c78eab051e0994462809912ad30ae86b8ce71856021a86bc5c71d3a05840af91331b861074615802b034e37bc0f585c116ee015406b8e8b00ba435c6a984ab1cee113c6bc50d796ee03446904d7982c205746bc4c2b82c2057c8998dc30b8e3a740238ce704062ddc02a8d2102ba) (ReplayFast.packedGroup 6 0xf1c5f84d89859e0e7a6c0c39f21fa086c2c548db8842236a6bec85722ea3fd26b9c2ad05422daa6b2c0712269088604882209aaf0ac41548be685eb0bd41cf4d4f8ab20fb439d4d4b8a7a43aa6a2c2ad05622eba675c61519d534f63a791189a731b743f44d35878202a41294d31869e2ec2695c3e5073d1d76025875c9a4b183c26790c71a23183c9824d0d8b1633ec0eb833e9a131ae44274d058c2241c267dc6d90dbe162a675c09d0469339e08682c7060d18f631e863f0b15338e1df817099bf11143ac428388960a0a66dc5c11b3d335e2d0929a9117112c4454ccf88a2463a665c4512319224622391ee80cf019c4484cc587ae4bca65ec54921e512662dd84988b3f16446be438f8b3e0e3a65cc05f269915961df92d482b301742b240ff82b203fa26fc41b09bd2f0610090ee90d3154c434485587a62152331c5550cc52d8e03991d488c300fc2304a5180d643724fec53d25e926ce01e90aa91270ecc985488583e245720b4c04902d120f6034883c8b8b197c2e282610bfe18e241cc15b10711e16029878490eb014c7ec486987b21cb242ac54f2521202636c86df0c311f96166875e8e571d4c442450b8e9e02d218dd0c10e5e1cac285831b0fd51e9e2ac83ed0e6d1e9609b83e506791dd632080b48ecb432c44d475f850e0a2c04692c48db70ef495083048cc7193436d87328b37166c25e46378c8e162a2d6c6210b471364430459ba36a01e425b452987d6190c88543278db648da192c32706ee0c92291c5ff0c6d129601985951119128602e84a48933163c3f2449782be05842d6443180fa490c434438f85d206da141c06b1d69078e3af81ce836b0c540e840b380ea04f202ac0b300aa0e3c0398bc1228d015621881b50b3601547f98ccf0166078c6718ea10956037c65e41e38b36168c2e9828303c617ea141c00f24b502ce0da805502ba02cc141859b1fe61282141c0b300aa0574141849703123fcc44d8a511cde111c72a449799ce0a0e1c78528816702cc0da805519c60e3c14180b3036a338c02a852d0a4646240ae81891fe6343444d438f801e01040c4427d80d61e92059c0550b461e9c43a87a700aa168c7d187a700aa06d406b83990a460e3c1ca82870eca09f40078057016601b4037935713fa1744383873b067e2022059c1b501ae01540ad81610b3633ac6658ff30eea335c24c87ad092e1e8405982230496331401f85a122dd09f606b81b500aa1d940c48ff30cc6010413e84988cc701540c48ff30f4e168c0da80d71a42188c24b86628ecb14b42918ccf0eca14b4291806d098120260ae8ac916da2da46928b628cc7198c4048e0b1c1e386c6ea8e071a7a01ac22288549013198c1cc838f050e062424c93570082057c0b0892f126200aa3d3c0550cfa14b42918d108933336c66f8ceb19ae332c222927083c7056c0b080ab03c3188405641b580aa07842d18d0503c6387c02a81b50507385c2cd41e3836a078402a852d0732148c1c7841f2322078c0c48079050a0a0c3d341e383c601547f9841f036a464424c80d70732057c1c78161101212ac03c84b51bc2398c015828704be24ba404c055083e06d48c881e10ba60e64291838f050a2024300867d0506195438092410e6d218e3488622901314b429187a7897a01540f085d31a55078e0da81e30a5334c42cd41e38a52078c24c80f51cdd14a60da841f232214a46b987a7093114a624c80790f4d0a0e00e85d3083e168c300867d0caa14a42c541e383c2078c0178031050648fc9258cfa850701540f18033006a0a0c7f98db68507312402a41e3836a01542cd8e172696166c21d849900aa07842d180d70a46180433e86230c4a11a424b824b03c618b414180f51bce3cf46a7428382c205741418077019d1e9e07a8d4a83c7020407a81e28c3b007c8ce45298a460e3c1ca85290dae1cdc37a86b4893301540da84991c1610c4224844d0c39126624c80791a7a06d402a80d11a12037474a4499883e06d48c881e100aa057c0b08189005634849248e07093237541c783952482220471183471b120c744d944998b46114c7078691092e188a0dac1e1001e0624026804901e2381c0da844908a6382c4048862836b003c0c4804901e235940258dad009a381c01681e101ae06d470587071c06126402d88811b1106d60078189009203c46b2804b1b5a0134703802d03c2035c02f81b5093312648f287a68f4b1734896427d801e09f23b2c4c10cc70e641c792528933168493d41e1810201542cd81e11fe632e424c844f08aa3a843d28e4e893307842cd80551fe632e472d8449093239ca2d6c1a5009600aa0f0c1e101e2384a24cc0f501b64a7474341e18b36020406b805502b6058424c85ad005a00d40198d4f1b0202cc0f0824b03c516b624c87651b1a166c3b284990cc6107c2d69191009a395470387a581b612ac6a245ad8b361d9424c86630f4a01540af81610b5a44cc0f080611d1e383c6f38595107516b66b98e0701b635120f0c5ad03c11e9602a8d4f001e468a331c4990eca166c02a8663001e01e470b8d568cc712643b28d8d0f4a164c24c876501ae0e641c782870cc637547078e1b0956224c5b34d319c2e0152331cd7301b634e4331883b80ba202a3d2c4990eca166c3d28e0f0956036469e47a59b1a107c8c8804b0bc2035c02a815b01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c3c887eb0f820dec16c822ea35b0f4c36891ad10a94f063a98774a77f085c87d824f277b012c138c5a9038d077e13881dea7771e5c847d0c5211d4ee63e0889f211f27f455a426f8e7e18d4847426b84de0de413553b7822232229dac71105d94bfe2a1811125fd4ece7b691cb1fe14a3e101908880a7014c94753b1a762306c1a88c44a7630d341a78c24a107133c84153af84a6093c9d6c04b25554eae025804906054ea62ca81b6a74f0e9411a53a5860e013c18253a38032003c05753a1804a005c055539f877e4e629ced1b30dee4dca9cdd37b008a0c0a9ccc11d20124c4a90bc483242e4c226dccdb9193549ae935828ea39f054c02091cf010d4e5e0fa8efaa72b33c43888ce8a727185464d4463843a028423153918b521694184538f8f0a127a682c6291a0a326a6abcd5717a20aac63e538da2b61d5c829538b8b5618929c4c2a5171d4a1e2fb9286a70f276c3a18a2ca70b275c3a18a28a707087498a53818352069c143537fa38e1c629bed2e5063d4dee181936103894de62d78624a6ef1b443984d0d85961b0c3608d0ca4531c3c91446518c9619442c55375a6e646f26c4c70d1b114dce024804b06110cb61968b5f05562eba196c2a5055e2f9a048c091065908de2a283bf046d49b693684f8a6e30274309853b24f54dbe133812526db072c19e536b834a06ac182536993ea27e4015536782b643dc2a289f8a17342e442a5009a6c240241814fd98d6e3f629b2d309238e4d529b0c3030b660c1a86bc55721ad04861df81210612012c0b650858c6a4d848429076a6c7207c3bb84810a1a139a9b0c6110c6a41c48839076a6bf0ecc11a935da38e1c7a695c2cb1a554d6e9828c9ca6b31adc38f853d18190dfe3ce837ea6af02548885355813a185411953538aca0e2c990535184264c129a7c73d0ee909a61eb87c504d14a6e1f0929aa69b084c117534b8ea24c828dad1b5001e46f29a2c63504d94cce1ef90ca9ffb0f7c7fe530b8d861b0431e53058766224c8e38ceaa5eb155c92852f3879e0f5c63052f18aae436a7fec0b71ff94b7e1f08e46a5ab0f7c85f52c584024052959c3d507ae2d42950cef31dc2080477b529d8eaa0afa94dc7531c8d4a4609e8152a50f177c384527b899e0a8c1eb8635256535166a28b8f055e31f2935d2630981494e09a919aa49349247ed92df1e09492692481f704063f12926d2e32035492e12083029ae735cc5c7829d17f5492677181eb1de149061ef840ca0cf176c32a504d83ba4b8c6b285d51e1241341059066a47f1e4c63552378a3e027c049521f840a08240f79020a43b393c8cd521b8c36376e6ed858aa3e7146467151efa3a621ca792c4471e4947b6267848483c3078412651e5891201d486551e1877a0484051816ca3a7225c8ddd0c110a906060ae818102f93e568d18cd5040e33927c8c5130a2e130276aced51f2a3e428d1ccd11c0a082c70a519d88be13027cac20b1f29464e7028dd703e63342879d0f31df546467258ea9040237428c7ce4b1d52082c67a401180da021c00880ce8c6f108c29746058aaa198c31b8604a31b45642c542f785ee0e7a892c3bd02b604741818241047244928b7c13722de1e928c4c4c918c545de8148efb03fe3f42863c5570912431c865516f8682177c8a4807702f945ae26a88a4a2d31f74192515d87c210328aac07b21bd442e971932f221544b61ef8408a25701c4443464987d6192288ec6dd0f4d446e2a78cc4a21b085c86ec3e921b91b3e36586cf220321348e948618152151443050f39dde07ac79d50ef8e9e391a327c2cb1ce63d44386864ea1d7099c1bd831ea1cf1d2c6f94289816e072c14450dd8c8a447218dc7c309920c6a86bc38b059a393c8654dc3887613fa327c2cb1ea20f8c3878d0c8c93193c3248dc2a18f04c4727421f843e376a855cf99263e40a27ecc1ad06093e8e35b8e229e7b30340e68c5490970fb42ac884a9c8f19047234eb582921222757c4c91d57109c24147e587160e4c3f24ea18aae191406692509b9f06ac6e74529856e085c1f586430a52367c2ef88989d3b190c05a4e95869e26e2747c34f14ad3a2e28992f09d0f0e2c1814e778e1e086c1cf4e73877a06f436183048637109c3fb848284d30c6c134417f82fe022609a80889cdf1cf436e93329cc7184410982309c1f383c6094e5f8102054a72dc1bd0d860c2272ac2bd0d51393e06491ba9c8f15543024e3fa18a1c7271dc0cb243938ce0af82cd21cd38be0e68b8e818f099c1bd83288183031c0604e238376047c1844237824208da3f1c7e31145387e0dd91a49c371ab435f4e178ab2436a41bc8370c2d046608c81210055384e1e483cb15f5383e05e8b4e9097212c03b91ec9c170a841588c129b7334445ee8d4b1b71381e03d91489b6f0e4c1c283991b6d0306060802a9c0710849ae46b5859e1ad235fc6bf136537fe105888c9bf70c14183804f038937de4b5896f0b1537ce5118a270b1537ae3088bdc9bcf0b3c36091549bc31adc38d88730a7a2ad26edc46509c137565a78d111675373e166802a9b9726f41a789489b8f1b0c3844dc3877a439c87e82cf0b1536fe15682a916bd36e664a930917bd367e1438d9f051536de87e924d073d36ce1e583c7163136b6025929e9b4f012c8de4d8d879236326cfc077110d36663a787749b1b) (ReplayFast.packedGroup 6 0x2b541a8834f1616193c58c4f519b7205a41768e8f1bc21e4c635860f099e2c9c2a983d913ae276c8ad8fc3078235145c7887d0c5e3d447cc938d20e24ec408e931323c21f9412583029f33275c4ed87931f324ec4989824709b642a27ccc3c1211a091c0b68f6d023604540698e3b1f313d466f0879318d6183c63982170782056c1f1904d1c5641c47a8839f184a0b4c35e90790b561b12826c3e31bc21e4c635904d184a0ebc69290838bd2226a826c2cb22493f0e7e1818d07520ac459d908315f53f0e5fd8b2718d64fa49e686351f853a3e0c182ed1b7205a4978904d03260ac41d482c3271a3a3c3c991f5069e4b42747ce8f152d41360b4915b25e22fec9f48db90c6a31145fd82c3171e0734826901a85db36e40b4915b05da37846ab90d3031a2b9c30890e515ce184493c8b0b15aa0b1484252bf8a8a046ca0350d39aae2f4430890d321cb18a41629070a1a7355c5e886111bc249e461282c5171e42160d78b129bc337840c9818d148537865528187164d0bb60c182ec8c03434c42a42ed82d2355c6dc915b210a0b040c983a9271a155c86d82ed1bc241c4314860124f241dc31a94049bc318446f593c724f22f0a176ca6b152e0bb453d4db982d231f40c9818d15822d3c6dc8c5f1bc2060c65183c1144e288c63e915b1c16304c8478c3d023a4c4c8f090d7060609045d7834f2719423e1d4834b13fa43948bd4de183062f9c6ab8c7d22b60b04609938d04264f6c4299279193536e60b48c7d031a4bc45a7416986de05a2137d2bf04d505a66dc8169077210341ed83df07161044148929304de37843c9937125ca423c5f6924b823a492c989508f8e7e18d40e6908f16164d6459d52e58e7e2dec5b58ba917464c4c29e92e4a6e31cfc60d8bf118a24d66989854125cb183c04a927a9bc31cfc97291ad276a18d40e693b31bc2423e05e9319219e09aa6f0c6350e7e290c1da854326b23784183810d211e22a4456878d0f96059c069826aa6b3225c860908f90aa2d22137d29308220a441dc840d07be0f6c39f83af211e1e4c8fa82c925a20d341378c0d181214f435e860f254a4234086824702d94b4639f8b6b21062e8a8fac73f17e2420c628508fa5ca46b49da834d04df07341374fc38aa64b42137c73f04de4b8c8144db986de10441488e8702d21cfc7e18ae7030e0f642a98a6b077610345ef83dd177218d405e8cc5115222b486287cb13fa09b45e1837324f24b046dc4fc39d0e05a48478fc326b20f74990840d16160eec8fa53598c220ecc39f841105224ee41dd840d07164dc41768bed023a4c4c9a98303012a4d640d6930ca6e3306c5f88c5524f24dc462853b987661cfc8d682ed276b2a5c0c38b189f87423c0b486110e7e10441488e8705ae0afc1ee840d07764b940d78fc321920d3454b508f9d0e0f6c8a293210776423c9d9cb0b23eb061c545508fa28a0eec1c183db02d21cfc20882911d0e4b940d790c91486154c39f90c90c224ee411980d3211e4eec8fa508fa11e22a2986d1c704654b9652b818715a946b657d818714f53a1e1b794130821383e09591ac85db18d4308821304d21eec43c930d01da19da0b4c16907724a4c8a2940d22fa383c1768c3d06d2047498993210822090474342ed969e304c5d78c5f194e0b241a6855307ae1b4409592cf25ca05ea0b4cbaf17ce05a41dd914518be0c845a782ed187a0da408e931326420cb61c5900885db055c1e98ca3076606bc35e834d05920bb43e887eb04264c94609432187be44a20b4cbe7065a2ebc8be8ac107be02649908ca7187a06bc96b8383070a4b1c15f8401042a317c1e9834d05921b449d993b511521f6c9bb8321064618bc0e58125051e05a47a781c1240201140a9416982d246f49e1c04102a50b6e0aa93c305b6059aa0ac183182950261628c3f17622fa40d78cad22b65022a09c183057d50463c98c32a81f060c161540d87be4b5aa05c3d326ed3f0e8468af31fe108961d5822505ca0b647e154098c222c4a9f3c3db27cd4ed61d587bd0fa64ed411942158f4a09e499e4097842a025c11a5407814a05baa02cbed06962fc2a01c3a925814f6e9ed8c3ca8030fbc8ad863520ee18048388611178618444fe8bdea7ff0ea438e52539c9e494c015517f8bba45fa9fec42709cd4fee26c849aa7f30f441ec8c60a7ef084c1d58760a41f0eec9074d358c4234d29fac6bd16854f861d7871ea727431438c82e18f7a1d841708230a20f18441d990c52726141c38e4601a20e18049f0539384260ecc3de876105b2398a842cbd118fa456c63f8bfb058242126f5d3930c1e37aa9c9d39317cd4fce2d78622a6db008c00e80ce858f0dec163936d04cd4fc636e873a9cdf0f9c7375289879e4a229f7cb2705622d3a9f6c2c905d93b9e2898ee6a5f70f4c97d8328a6830fa40669340a7d71b1438453778a9e4dda9f4ce0b054631f29f3c3650815443e1ef910ea7cb0f7c96e53e3808202b29f0c56f0ca94f7e1688340a7bb32b442a8ca6a62f4c5c3f653db8696317a9ecc27b23f246729ebc0b504fe3ffa9eac5d30b154f4e1c18340a7a3137427453cf8702432a16dc2e305b6497411753c387564f0a9e6c3c907ae31fa9e5d2f317e20f4c60a42df85be08ba9e4c1cb016e0a129e3cbc906962f429e2c27f05810a065fd874b182502461408090a787)) (q (ReplayFast.packedGroup 6 0x487c77b81ed1e2518de1668397059e18da08cc3bf1b9e0c1c18281a502313fa62a2849a9adf15dc6b74fcb8b5e44e24acc56f12b12a760cc81951539293e0cc8195149d2fce7e582ad053a2fca7e5cb6705422e326c0c3bd1b013e6603992a685f3011493e42f585f20bd279ec70b05964812781c19515213ba67748f3d1e0607ac10192a09e7b3ba410581f525413c0e77281f71f8d3ba67748f0303ce07fc9504f03a04207a47894ee99fd23f2c0f98ee89de3047c08b8e4e9cbf48c424f4e2f9c5e404480a820b1de138be7178f0503ea3bf2717c1f703e6412a6f3c117023e38ea5b2c2cd022e042a5abc2a9158d2d565aa8b65053a0a5c5ab4b65976a0a945b24acda0c63c0c809873520912b2656682a1055a2b22566caf1053a2b326c4c199031e2b322c0cacd054a2b7a110c3bf02b616041108d889a8b13345ca4d31879e4b3a5aac2a905420ab45aa4b138a9213e2091c01b001e048a3c0c551025605ea1e5c3cd07962d42199c73f19890c461a682c90f010b063c28af32396127a11dc23b241d0a3666291031a210a06881871c82d30a341b6828d05820a0472f811d26260c941df81690cc60c441c593990aca4d8418186c1034a092c8c643119cbe05a488c82c3051a0b041df8281023a49e419283331a8a056c38590fd1bce181472d889b09b618a46f584d520c10a360b4831107ce0fac33181dd05820c441c082811cbe42147e1816907d60b0c1f3838d1a8a2c4c3c98f3d275e16ac146862296270a0472f90851f860ccc0b4831107d60b0c1f383811a8a0b048558edf035e2c4c7178fc48dd30b249fb43119a62397c1408fc306224ec4842833302d2351488c855522161cdc7cc86e91e7b42b480d90790d7a3cf2856c3331a8a1d2c7178c730d7a405a698ce5f1a6205a2589ce5f058a35141608fe51626070495f8deaa1572f440c68ae6a10b3094838c18d1615413609c81d506853f0e5c7818d15a93e6672f8d45202238bc8294edfa39648040b64e5f86de05a41608e0f877645726dcd36d1c1e162a19bc875039216bc24d433398fa06345a74105820a0e7a192c91d031a276a140c1690e160b042ac80b50c5e0ccc9078d45066e0fb42448fff0f4e056c14083bf26260db487e808d01121b9c9b9428182d244741608333241e35143d38281064a0fc69d88b8b16f60d2c5c743258de6414a140c2c102d21c2c3d380b507da3ffc2ac862f0666483c6a28337091204c40828db907820e8488e90a7024a02dc3639119249e35141f88e2f050209ac3e487dd064a4ec41fb8b8e9c5f493c140874b1c5d0fc663e8c3d17ce304c5d783f1042607346e992b09b73056c87e839f1cbe0242199c3331b71397e7278d578146046c0b64337a6ce289c4ed9403144e1d2c4ed4105866e0412199c16905820eec920836b04771e9c1dd924107da156424483331ffe02d40ad870b020a0e7c048823b028205b2160c1690582397c6f08e871d1e3b7c6ab8d450f4e1b5c2ac90db016a3ffc85983ed0912431c30281bf028e1bbc9244f51a2da3b2c0758f029dbf397c6f08db99b7205a2747c8e30326275a743c8e70326276a72fc2c102d20f8496c4e278d7a044476f4e0f8c3a00940674db9a7ae0b0a698d11905850c8654581931849041608286b085830c841608de086234ce40b442c182d20c843d380b51a620db40b483210ab2436c18891190581355e5c7819314ad34c61f6855902ba1c2c7ff90db091202440988db886232f440c98a6a8583375430883b302d2378405a8fff216602dc3178d57058234c45528a7b152e36343a582131c4e414c80d8311215934c60c98099188a34c45fd4dd598fa064c5604db9878646c2358c6b105a934c610983cf26511ede16483ad02aa084c858432182d20dbc2089119057d05a60b48cad064231fc8ad8193031a0ac45618b510f6e50541d48793193a344445187fd22f6155c86d8d3118c11ede0b4832118fe06345a88193158632b41588183195a2fa4308915b058241c4314927928110c860b48cad1b72383c9498c1505460c845a880bd252630545d883bb228a31840e693cb1baa1e4c64e860f0a820dbc89492c70716492c61f834d215607341d782c927c20d3444b889d0f8a1f643db87d504d60c7c1778661024a043472f820e9c1f36e40b48cad17d20aac3088ca50a7a37547078213264a30526eac36f1ba9383e9ad935726bd375665286b70d7a4d4c61f4db982d22b0c0c38b5107be4b640b48ac3030e3a1c5a84d0587a61b449bb91ab259d1fee1d687fa916306bc5c747fb8a7e4a02327d1351aca01ec0a942ed82aa055c521416985da0d240b4915b0c9e3784458818d079a0ea49f783f90ff643146ea9279161627f45a148b182d2193c176915b06da0d9c6228b27069230941648e0f18ed193e0c1816922b60bb432783491162064c1e683a905620fe43fc87fb218243146888db91a0a1e4c64a89fd06da30ca682c3a922b60d241e683f90ff6431468882c11d1e34145ee4e8fa57e49e40e094011fca2ee45f681af16d536e63278a7b22362aea458c16922b60bb43278bfb0c6a4fa49788bfb188a0b0c5c79077039a4932327c34918fa0f341d4864f11621ff46a283f88c9f4f741b38c5e85db36e40b4915b05da3a3c6f0815b0f263f0c7a8818d079a0ea41588919123a375445187fd07f2) (q (ReplayFast.packedGroup 6 0x3bae1f6934a9b1336247e14e07809609040e2856f1c0d3b6e17e93ac9db345847f34ed7a2ee07cc0f38eee9d2b251c74a89d69dab24d449b834b126538be0f3901a9b5b09046d6483f8b9a466237ec47d00721bf441f4e03a48647e419e4dbd83ce3bd25dfc47d045a2efa665c1af199535f677a81e71e21332e77787111dd929160ca8a4497e7490420883b9057d2b3609a91d4926324c47758f1503ce3be2498c93103fe07cc7e649319fd607a48114847a4fa130240dd08d2016079c81f47e582764c82328c2cf0ca21f923c0c18314751dee1a583f88c3f27f435e861e8ef30f640bd44bba28e12ea3afcd7d08aa113c82a46db83ba44d42b787788d6b07040e1800f0ade221a325c36926a5129610184a48c7f07c4665463787a21e02316c3bb24810e3e01d838e8b8b03149c1421f8c96087a2cbc3cf256114969c0875e897b01f498e42f582b60bec8f982f4894f0f5c47f44658aea160c315417f87661c6a064cb1110aa2caa059c54b0a9a15245a640098eaa02cc064868b0d42002423240c9894e1a24341867f02fe0efc08e87550dee1c143758307059649e4322863f03ba38bc16b8acd097a24c406444bd96aa077456644659dce1192253c7050dee1d5400480b3094e0b2c2b28a3a894f28ec870811d0aca3e440a982cd00fa04f2232d0e114751166290852b097905fe0048755147504d600c800f015502fe2f0858a801300243458135077a19fc5ab86890d06155c0598705017e18b488984b90b62108437b86eb1dfe1ad431e40bf8d160ef433f8b57083e4c2c05f80c9877a2d5c36d8307037a032205fc1432335002609a85570166380c37b870500121a8405f4009826a1bdc38285570166380c0048695017f12f423383bd26d6155c711817e801302cc2ab9251026a1bdc38286db04ae06f438086a7098644341de936b0dd61d5470181770e9e1cf432b8537094e130429286b5043616e405f85970c6e00242328ef70a961574423881b0ef63c8479184591dae163c2e291310bd91dee2c984470bda3ca47958ed910ae17fc43692228c6f18dc22784551f36036c82a46379afa18dc06d8f9c8c6f112406d8f9e8b2f06645c640bf8c6e2fcc00480bf040e119205fcf0d088e3c3a004cf051e723cdc79a8edb1e3e3ccc79382610d5a165c2ff841500ca17144378877109e1dec00480be97e72fcc104820b08aa411a5f9cbf3040a35f682c844920b92fce83d844920f918de5f98ed501b23c147848f071e0235f424c44a7877a155c928815d094e36f42a386372336050c1834f95a40e32e277fc6c3037a16da10dc58b0436486a77bcb6d05422e4a70fcf0508cb3bfc2238f00846f15bc8a341358aae02cc09a86950cfe12f492884650e0a1bdc31585af046d04d60598557026a4ccc6edc183057924e630a8f78826b24e46ed87050d361a243aa80b31f2a060c0d385571c064cf489a801b001e04d490e4ddb8e0a155c05986f71b7b15941c590ca92731d5438280b31bb624e43538dbd0c7e04647ca49398aae4f3c49c4ddb8e0a155c05983bf21960e2c9cc49398bf21bd43418dfb1c060b3c6ed4237a19604ee1c5838106090466971813b22910326167863c8043008400980ae81671d54059868b0d060db48538e2f149e02cc345836d0d0608dc8538e2f0cfe0ef45ab89392616362406180c9023124e6717893896af069486944b3877a093c70f8252846f1d5411b913916ad08de3aa870501661a2c25986890d0619fc06180c91dee08dc8538f959c5e293a11bc2371fd210748594ef781661a2c34491252155373e7ca91a29b4f148429584b69a570edc8cf48db82ba34aa059c7550e0a02cc3828da71b9e1a841de85570186032446d4119a3c204626e7c75506da373c059c6f7147604742b2815305960b340594dcf86da1d546d38557019a030c06490db0e024c7c7178dcf09b21a5437b8e230db63bdc08c8939833224e277bc36d0a8e3bda6e7c0c30192155c1b683bd11b7236c37b8e231b9e0c1418381a520c53e567ca8205041238f285ad1a321693bde061855702ba0ef40d281bb015a094c1c9839b21ee3bc437b8306926324e415089309c5f3bdc71750d38352093a72fc5350a66319a6d3c36d1cbe1a5c35090d308be369c87286f706124dd408f849f0b4648c48d7856f266943961df854526764412869c7551cbe434c5ab4e5f8eaa397c26c84af0d3643945abd125147516062c082ad16ad43961b680cd21b6449498f90e4a24b0db49ce9312a16b38346688e151122382272fc755216a117c72f868f224a44e693c8a3aa24b117c1b68557019a49e425b90db04ee43965aa8e2f149d397e1b686a71b4e17e437a910506124dd408f8e5ea16b0db43aa90e5216a1bdc858931314752b365668e2f1a8942d66b7895906da155c06490630dee451c18490b5221716bc31550e586da1a9c37a90b1262642aa6d3c0fb1fd2369c24f50d3819a0af2859c6f70231224602f8890a1634dcc8d94ddb8bee17e437a868f1bf606ac1c98ddaa15b181c02a4a5da15a298c1508a5ca15b0aa414b8a72a15702c476450638aae236c7784d4589a635122d8c2570866312c2d88308a09316942d48304a02b0f4c97483289ea32aa404d8c6e946706540c78a329e2724ac15489369d933d448b680ed01ee3b2277bd21f1dee07c41038ef29def) (ReplayFast.packedGroup 6 0x16a4377903f19ba39442298e71159239ec3808e850e461c2c7e18cff1f3a1a7c3838e791c6a196c0f98bb299ff39ec1cd83910e160a1c70681ef24c130ae07d830d025a00c446c8c2b19ba03c47064c2b825a0c3401888770e02411c1c8838911b2103c2d48ac90dde40fc28c8c2b0f26438476f4c2b8a420e443858de11d6a30ac6768cd119aa1c8c1fa8c7f032a2aa2615c70b089239947048e310e460fd41028b929593173c81e48d990ee14ac28c8f9d1b5a128a43bc52b0a321274624849a861b0c3409680311e52339473a844d1d1240b41a3c0e51a3d0c36096803101f60b0e82a8cdd088e3362138cf9d0811074e8c58ce1089e39c2096c031008a4a9c096827125560b0c73a8e7f00e23cd40378d931bca01b46a4852107220e5c0a8814d1c6a074c6b842c3825a014c022827107224a9c036852100de0614038830d068e39741618d90868f0e441cd8285088e38546a88ded04ba054467f430d806204b4029804504e24aac0e092a700da01bc0388241061a111c6a880d31a3d0c362908391072e39746f18d471b2239a479a8151029a38c46b681d385ce074a096d2a700da1484018852b025a12e2161c39107360a146f18d471c1209740f88d78825b4a9c0368521003e00c4387852b0e1a069409682c31cea16a48d5858a85874a9c03780311b2601c46f2806d1a920b5c2908391072e3cd40e981511c69074e0c2834903ea0c5419e8acb017a458a096d2a705ae01bc038812d088e0b0c1a48347061a0e241cb81d31b210d1e1c483971bc6074e0a681d2861b0c540fa8ed885870e241cb8151029a38c40e9d1ff060d04b6953806d00de01c402b803110ee2b246a88ded1b2e0b0c12c812d06da38f2096c5cd062a074c3d7830d02f204b40a68d768587365c6f68d51072214840c2870f0e160e5c615868d0caa0b0c2eb8369068e3a9c71e84f7062e2362615c5210a561302564d2a700da00c429585210b5230aa43bd2a700da14840378071006214ac43b8ac92357173c2604ac987220e6c1428521030a354470a8ded1b2e097467f836902f22b2267fcd971bda0e441cb8cff1c7921de1c8839b254e01b40388285003e1c3c38681a50b1616a40de8e15217e2d523d9ce751cba1114744403180623e643d9406387360e240e081c70b5e094a018c06320f600c407d8e5c8063018c22b8031100e07dc07d8876900f03ec4034b878cd21c1475e4b818bfe196430b48079cae201c43bd1f91bc5201e2e084a91cca201c42b90d502b212ac6a348078bda212433285e79cc23e74704403180c6107c21d870f0a560e741c48521072214641cb81a50b1a179c2c780bf22fe201c07d8e571e4600c473086ff0dee3e7419f8e311cda102c704831707ea2e023d9c06301f63362031c1a50e1a1c3c20f91ab0b1617642dc85210a3214ac1ce917f017e2e1c22884550b2610547cc8ce1199a33cc67684ab197e099403187b319a219940f891f111091ece0cf90631f3a33a42ff863910de21dc42787b30d5a073c67881f50dfe33528d5cb8708a211542d9856d19c23a5c039814724ca05446ca8d7523f238e43c48de88adb16cc2d78593082a0e441cb84ab046e015c03e807f00e6330c6668ce919e232fc2e084a919da17fc132856d19e61bcc19e919e8adb067c356831d0ada1ecc0e951a3a72a33d25c3d07b170e434e7cc8ce4a0f706942d490d2970f114c74484ab01b2354239ace3d07220e5c6cb91f91bda0cf418a919f1d4e41ec0f9873505ae2e1c95586bd1d49467e386870b0bba1b828ccc05b0655463688489b2a2ef3a9472e8ea71aee1ab4780516d806a483205fc70f0e1a107c05f51618072334a8aec60b0006213a19dc70d0e16177c19d86e0a2b7115437f8df90de637f42cf8859222a26cc0a78d62a29b111c4d951398b261154915513188aa395a892c4b51a9944862e0805d1c12164c2f8885f23c60caa889c70d05fa16cc362510da212426a872c0e71c29434e387870d083e4f52859c04b048246ca3acc44f00be1d627cec6991f3900c6387852b073a148428c8e6b1ca2107c8bf402f805e00c467e50ab8e223a12846c44f00ba1d6283ec47d085941ee0258d1f01a212ac6a848079bd2378c4038df0a0bb01742fe4f9d8e1e41722dac5d90b6a3e72831c70f0cae1964674905d84864de282cc4a919d90cae22a832a836b017420f870f0e1a1c2c0d285b50b16163482c905d0dc206d46d0505d8e1a1c2c82e50598e1a1c2c82c905d8dc23a9a82cc70d0e1611543708e6aa0ab113c22a8e509093163c42450479cda112467a503f99e63a042248e6a9f9b0c5c18e8d8e9f8733346f284491bc53e7e18a8da09bc328ec6f04f9d8952395a7cdcf9b089611447284f9b9ce2111c72b45b58e1e1c340d2841d0b6a162a79bc70f07360e443858f371bba38c42e08f4322ae390c32b86750bb219548938e389e6f107c387870d034a3cdc2c585b90bb247ac8a68e649e733ab47a18e609e6f16bc2d98f370b8237c46fc866d22413cde44191e91d613cd62df85c11bc93cae7958d491a76189c6ac4f2ba2ea43544428df51fea3792794ce751cba11246724f238b2616447344f2180c607c412e81e29e1f1d1c9664f098b26111c8e24f05877605b2780c2e70d7d3bfe17d91ca83c717040f14ef787720aec20746498e161922776c4891135)))) (q (q (ReplayFast.packedGroup 6 0x1c3c386866f0cbe37b44f691950e2216cc752465f8cde095c0188b9d03da38f437f87111d49158e018870f189216bc7ce86231a3e11a401c85630cbe10b22b1ce1500620e241c8859d1d4a1bfc71e840b07ea158c6cb81471b9e2e3232fcf9d1c2a312468f8031100245d441e80e71b2e051c6724069805e00142e480310e1e01a473285930cbe3ab462485af1f3a188c6938e1d08d200e433988628cbf164c2e480310cd217ac42b9175107a36740a38cb919d901a62e480310962286c4068813222a217c44880690ce617ac2c788b480d312c450d880d222a2244034881310be172401882710cce426c2f585fd03ee19a413e865f1c312246018870f189216bc7ce8623112211a43398d0b22c23822034c05f00d2236250dc031107a489c02f88d980ca32fc0a38d36916b355473080650b2648ba448c0310e16324c3a08c8e8ccf00c438782710cce382469f8065244e2034409911510be17ac3348e19189216bc3118d0b08d24582333c0311f3a198469d8df100ca19a491746618e1e1c2c13d90668cbf3e742f3c1511c8109f66748f9d19a109c62c9858f0bcd00be00285c904ae00c47548ebd1cda164c0178eb704e238ac33685eb10ae45d4258922700ca357a138c02f1d6e164c018870f0e1609c42b786550962096413d8d5f1c02019413e85fd03ee392c2f1c15119e909c62c9803104e21d74699847d19a6200488a917510b220f48e28da30bc6455470045e383ea07dc7258347828a33d2138c02d007207141208d32805f31247ce8d331c5603542588d5e800b00bc13880050cca19643308e2b1f3a3ada002c257000a15bc01782710b921b1c018870b0bc63c8c38485eb10b244542b883471d8239b48a68d848ae3013c2b845e38876095c002856f005e09c4363862f0bc61724018870f06021bfc32f8e6d1b0a164c01e85eb10b2215c88a9175085a20f42348da30c4601ec75b847d1a6647548c7889119e9197e018870b068f1c8c64942718e7a00bc363862f04ae10ec00285e30b92130c018852b0a420e4428c870b0dee1d5c3828f2304e20d1c21e85eb10ae45d441e8ff5191e324c29b87250aba210c3ca8779166a4ccc244827909b6381c251465b9c82082c674443d87120e4420443479e46196450d402f8d8e095c002856f006200bc37b87051c7a45dc02781c50e0a1c2c3ab8389072210240a68241068e3392138c389072209c2017c0310e163aa4391802f1d3e3e7470a8667192500be391865b1169001612b80310e1e1c3438581a5000a162c30e8017038a197c01786f71d521c8c4f7402f8b92105c018870b005e163c21e402f8dfe0c0412b843b129e23645248f9d04823984720802f0b2637fa4a7c017010d197e0d2870d0e1e162c00b81c70c3a172412b843b082e00c41c4870b072e197c791843d129e2884183814d149333a47ce88d894431c2c01884170b923c8c21e82d705f627b479180311491253e3858031082e1724791843d05ae288417d894f1493286c3328f9d1ace382470d8e20929f1c2c4a78a3103ee1c8c3828361110e3802510c43b04ae020446c8f9d1e46286c720820b129d23666e7894f0cca42d232fc017038e0b5c0e280311cba3a9435686bf1aee0534672865f1d3e31247ce90e51a3d197e01889ed0cbe38541208346800b1b1c12b80310b1a16bc2d980051436196432d8e5d1d521c1471e9177029a339401a88d9101a4454307842c9437095c0188e9f1cc23ac433286610d5a386475b87051c823c046bd888d029a418a446c20b006a2232002c2570b6616bc2c685c90062001474f8e611d6217ac42c8857222a45d48a6883d1af6050c6cd40058bfe16cc2c685c90d8e095c26184170062001465a8ea50d5a22d439287270e463aa43828e3d22ee2364406884f0342068c51087138e261c54524855c91b320f40a18d96916b1c2c64940058bfe172420b870b0bd6215c002884d191a1b2464940058b9217ac42b9175000a489a431d215085910f632c85ff116a28c450d86c922010c360f991a084af095c21e830d0d3e236426d47398e46022a186c5a915920204018839b07221c2c18686ef0e720a1c5328863180e3014157873f23261c0c715486381021c2c4318c93055e464c6eb8367189d218e040829d23263894381872310c529965cf8b9d0c6a2d9a186c5a900621c3c38681a50d221a6c2fb830c90c738040f78e2a861b16a4018870f0e1a0e241c8870b034a162c18689ef277a0db420589c3055a1d0c7154691927e17dc2c5443d84ae16a45648e65006a017c018889b01e238747ce869f16ee3ab42dc8599030610f415f880d0482445483e8d26861b16a4387839b0e1a0e240d2858b14ca005c12981c484af0c3412b86911f3a33442d4803107360e443858ac90e7233b4666828704be2d9c6038c0503da1cfc66a870319e9095e12b830d8b5210ec295852115920be426042578df61c048d1412d8e4633b2018c12d061a16a4615825700622ecc380904719fe218c67487110df633c2431c70f10c533fe0968c2b04ae00c41868bb30e02411c2d4870f089233fc7348d790c4635b26bcc6911adb1c447304cff8df60c325d9cbb3089a112472b4bb399c2111466c4031825a30ac12b8031061a16a466e8e5108a639c43808e851766175437d8a651cfe1c4473c4bb3825a30ac12b8031061a) (ReplayFast.packedGroup 6 0x1ae469947298e1e0e241c8870b1d3e3aa431586b9848610a22ced11510b23c2219dc5bf0cd6455a096ceb1189234b2027c12d009e001443b803106761ca4670859d1a362e5423e8e8d102a039c708459d8602001474b859d10ee00c46248e8d101e384435c883d8e221c0474d46b9882e3a242df866d172e24ec5ca85ef0d72182c85e480f800a21dc0188241172a18545ac480d823a02c2394c14d02591c4e06f8d4c8ce700e483e465f9d3610a6205802e867704b4002887708761c3c19d847508ee10a42d4865f0cdf188c33e8da68cbf16a4018870f0e1a0694691875d1c3224fc2c585d50b9e37c49388eac885311dc23a80310cbe2e5c214866f0ce6347c65d805f19be3c22339cc491c823a7c4468ce88cdf00c42908391027e3bb232fc301006215c417d85af0be3158c758433b800a04be43b812e84af39144a1870f0e1a0e441cb81a50b52162c2ea85d1067e37e475f8317170904b600288771aea04b4097c031172904b623a84771af6312467e402fa3a200ba002c12d0cbe001426180310e1604bc12b86eb1c92082c4488cf284af1cf45cf8b9b0a6e152c2ae8843108a43048628f0f0e5a1ca45c683710e3a19643aa8b9c825f17c409685910d6e197c002825700620e241c8870b081a19cc384833b0cde39b4446812e867700c42908391041607d4776833b028e3332339c3910712103401885210e1639247258eed0676051c6ee8cd503ee19be8e88b8c825f00c42908391025e33d2096c65f000a095c018870b1c7a3a9c3758ea911223394096833b1bda07cc5cf87411735199e34686608be3001412b85f11d4a1b9c75345f1800a17c42c98f230dce39aa2f8c0310a420e442f8885710be45d48f186671cd219bc0978cf08cdf16fc65c4667800a00c40d285b30cde199c73585dfa2ea1c3c386893f0b16177c7d38de28ccf00c429083910dce19cc0978cf28be316fc32f80310cce19bc2f8467380be0caa337c65f000a19bc3738e488cdf082c44886e719e5199e0188e450be2082c0fa8cf1255237e232fc0050dfe197c3798ebe8cbf1bfc002825700621bcc7538e6b0b7e3c8c3828ec30cbe17ac42c9115229a053c6c1465f8cd219cc0458f9d1c49172679185bf2411158e5cb86bd16e500160028149829204b2291c0310bd510fe2c986ad0bd6216488a9139085e10ac8ae8ce8825b00c4034c52107223bb2017c6671725001612b802f000a01a409685231c2a38f40188389072210fc3448ea9081619ba21fc02f04ae0014034812d0cbe051c672852300623a8c2b186951d3e166421f85ff12762e642e484170d92209c4098cb88cbf38f43638391072e365c1a0862789ee0c645c445639c2a38f41c483910e163aa420583f50e462e4a291c0310e161a843468ea91d4613d63918b9e825b195c12b84f50d421a340968ea289eb00c42908391025e373a096c2571d5238f42e4872309ea051c6728dcf03e604b46f644f59c7a1b1c1c8870b072e365c1a084f706323172096c2571f3a3a7c2cc8035006232e4406880f222a21c4216852308fa09647038d1e805f01a400286570b92095c0188593005e04b427a85eb10b2215c88a917510da20f46c7814719aa373c01a81f71f3a1a346698ddd1c82390c23e85231a1e096470344f58cae172412b80310a560e241c885190e16158c10582070bd6215c8ba886d107a22446e78cc3199a09f47ce86a10d1a33d4676852304b2381c2518173197610341fb8f50825b13d410588911b9e1a84346812d19e913d62c986570b9200c427a8e4b0e4617ac72188570d1a45d46e7883d028e363a27ac59300621a843448e051b9e390c31392a91bb900be32b85c90062455c42b9175107a00bc6c7814719723352017c0310e162e7c01885c90cae455c42b9175107a164c2b1889109ea1c8c017888d19e900be2e486570062455c42b9175107a164c2b184f50e4a1c8c44884c3082e1a5432f803122ae21642c9870b195e33a401786f719e1197e2e486571f2a455a27ac59309ea197c3448d9d028e2234676465f9d7a368c700868d028e429c7158cf501b6357a27ac03107120e4439e8743081a2e32034c00504ae00c41c483911cba38c40348e6d09ea197c3918e650d1a102c704866f87ea2e32333c741171d197e72e8e3109ea00c421f44f5841607d466c92a91bc510fe3858b9e80d3095c72e8cb1000a1724261841700621c2c39e86950d421a247308e091cca163c441820710b2215c8ba883d1b22051c66c843f09ea00bc37b8e68805f17fc356884f0342068c4a889450e4e1c4a002c5c90062001401780690cce399437b87051e4638c432f8661214e3824103866e8ccf00bc3828069005e0014018838907221c2c44886670eae102433088b51bba33540fb908d1e1122d62c98563111a3332333c5930ccd22460188521072204be0a38eec80d300bc00286c704ae00c41c883971d461c1471e8069028e365c1a0812e80d338f43638391072e33940348ded10c70cfc0f9917080d301a4672466f8be2215c8ba8a1a8ccf33b44468e428cbf378c718856380d617f2034d0a70cc2354406d8e14805f001412b802f00d2397475185630cbe385474f8667006214ac28c870b0e7e18443078bd9190e0904251466780620e241c8870b19261d0c3888c651d4a1bfc206465f84ae39742b18e9f0062)) (q (ReplayFast.packedGroup 6 0xe5c40693608827001443b803d00ca013c0f68e890876095c74b806304fe3a342c985bf006214ac2908673222a2164209920105f638e40fa8de909320cec74844138b2619cc88a885908fa3a5c6ba84e517b618442f54063806231242d782431c22082410381f119c238e46f48045112a15c40318e99096635d213fc22300ca001402781ed1d12164c0188e8d04fe3a442ff86590826346c23e88370ce5104e027800503da3a2401e804b0482384410481f119c21d6c6f4427f809e00140f68e89007a10ec2958521067637a40fb81f519c2054471c42578b2600c429585210b6609fc70882430eba3a3468d847d0ce620143eb83f504462e04748833b1bd207dc0fa825687eb16cc0e285c3008a38e41058ce084ff0824103825799c2104c71c41ed8df60014027803110ee16a412b82431c22312468d80d51a9a1c3c311868f0e1a06940f685d500ee221c2c58017038e0d8474d8e1107120e441fa41ed809e001474b88770b52095c17a8e9104863844032803d00620e6c1c88de9050e097c0f68e390ee235d42728c0084af001421d8da7009e001474685a9007a10ec018870f07361c341c48391034a173c2c58017253e071c12b86870d0638441298e9b04fe0fd671c840b07ea270a13fc04f000a3b6c3888e9684af1c3c2e7852b0a421c2c32a84b9214e09fc6f48e1103da0db471c404f80ca00f4002887708761c3c295870d0a421c2c0d28563009e16a42e7858b002e4a7c0e382f504ae195425c90a704fe172470c8df103da0db472045c988ea27ec26b89f884af0e6c1c4868704a6005c28c825721c2469217ac70f2685013e03282f508ea11dc0278e9f1892347a027c65f0ac6019417a847508ee179c32b800510ee00c41218e9f1a461d7485985b31aaa172402745e7800a21dc21d852b0a42167474f8d230cde1ca217ac56300ca001443b803105ea16742f38e9f0cc238543388c848cc3167474f8599006219846f6825721661a4468f45e785ea001443b8031190a158c17a865f0cc2001443b859d007a19ac6f881f703ea179c674465f800a1b342b142f58ac6001443b865f05ea31241218d1f0d961ae467c42f58ac600f417a868b100638540718d51214e37b40f781ed19ca054471e48038ac60bd43458729800a1b3621d852b0a4212e435cc03d214e1ae46eb8209040e33340a88ddc8d7300f40fb81f103ea33440a88e0485eb197c2b1803d000a21dc21d852b0a421aac19d86b90d960bd48598d0703ee07d465d81511a1d0bd61cd83911a7633e40fa82411a86472c17a80b08d9710ec295852122851ae621d852b0a42347c337c04b048246cc25c465f8cae158c0328005087600c429585210cde0cec32f8e9f1bda1664348c8030ce5197e03280310cbd19be0328657000a21dc01882430cbe03be0778e148cbf16fc2c98d188c13354469f81f11a75177e29585210675070612081c121c202c22cec70f27e512ce16b8e1a80cb001443b843b0e1e019472e85a9096619bc73044b380ca39740028e5708761c3c29585210e1612cc32b865d0ce2399470485cf0caa09fc25c44b38966158e21d80051b4d12ce2b1860700ca39742d480051cae21dc387839b0e1a0e240d285cf0b16005c0e284b31a26094c23c868713f512ce0328e5d0b520694386870f0b9e162c00b81c7038a001443b839b0a321d7487084b28ac7001412bc43b0a56469a032c0051cae00f443b80310b7e01946a3804f1026217c12b8e09048647dc73042438e1e16bc121862a84af00c410382090cea38c466c84131e4617aa032c03d000a10ec12b8e3103ea019212bc03d000a10ec0a88cd903ee01966f190a71b4d013e0329226807b001401e8e5710ee1c3c0278e61189216bc3158d13048603bc704404f800a00f472b887700621c3c386870b034a181c0278e5d0b7e163c33585ef10ae24fc5ca8b9d0c2a11e45ac8d1304821a9c2b185df232a39ac12b8de28ac700c42d981bd0ac639a219dd0a70971095e8ba90d5082e067c7f3883f0d9a1b44426860b174d04b637586aa809f001401881a50b5210ec387870d127e162c2e78da6807b001443b8031025a197c01e812d000a1bec41e8e96807b04b4027803d000a21dc01882570b6616742df833b1d2e13945d0860f22c90cee9069109067516767448ea508ea13945d04257825a1664027803d000a21dc20b80310e1e1c3438581a504ae16747448475128625045d3842d174a18242c588010cba16e486a8ea3109a46542eb8ded1d4e1b2c7f3459d84ae04b400288770b3a11d43358ba48b3b04b42cc800500621a443ae8d1b0b3a19ca348c257025a00140188e110cda2e7212bc12d0b32181c027803d000a00c432b86910b7e17bc12b916510b21d7427291150d56483437b8e968d2304b4002887700623a2432fc4751729095e2cc85bf0bde216488a920d0ce6346a096c04f000a21dc018870f07120e4438581a5025a3a342d7862b0c46090c32b82571d1216fc8b284e51d2e1bfc37b865e885300bc74d42578e1e1c34348412d809e001443b803108521ae412b812d09ca2e5a12bc10d0712146404a847702ea2e8452984e502223a945ba836d04ad1ae6027800510ee10a4018888b1e124634096442987120e4438585b30dfe1bdc37d872911161ae46918eb70eba10a235cc70f07120e443858c490c56) (q (ReplayFast.packedGroup 6 0x3472027c6ff222a00b42c78031009e05646f18df90ce626cc6838d630343090477f404f805a1bfc01881bd009e067c0fb81a0837b12ac6ad41a18b7617fc379858f03421ab449e884e834312ac6ae40e7806233440d08dd703ee448206dc02d0b1e148a02cc0650b7600b432c858f000a00c47288e0d19ba016490a80310ce6345c1208edb239639fc17d89b31ae1016601a85bb0cb2163c0188e350416455c42c885f222a478c3398cd31a2e11a48598d4900b20caa032cf99007b0114317852b0a42211a01cc00700723e640038039052216ec01686590b1e00c41cd8391007a336410485ef10ae435406d80651bc5036e12f84a0807b001c01c85bb005a19642c780310dfa00f40788cbb1db633c490a8031136633042b68570807b00c414885e51b9e3d0c42b886d000e00e42dd802d0cb217fc01e86390117096412f8d1d199900f60188007005a19647a1803901b6215c43685bb0bfe00f2027c4ab1a7500f6148839b072218e4255912704be347469d4039805a18bc2c780050062394437e8d1700723d0c42b803d01e2337201ec02d0b1e00c48ea806d00e23caa01cc005005a00c42c78e510dfa345c0f882091bca1e1c66e402d800a00b473c8c491a2e3e74706803919ba035417c8d488073312468b8f9d01ce3832016d07b005a3a7c6248f9d1a3e385407390d2805b12a401883910e160e5c01682911f3a09c47308ead082a00e45cf803d1d62013c04586f31c06467a027c70b173e24ec2dd859f0d5a1c8c42b884d1d6e18c43508b9c807b3e7420f870f0a560e742908519034a16cc37b917f0e723ada01ccf9d1f3233a4018865b03ee37c42f0878300d100b61cd8391005a019401c8dd703ee3e6413e403983e208247cc8ccc805b013c01c81bd1c3200f4884802c837b06f47568c491f96349c0738cec837b00c47a1885910be44548f1802d037a07142b788510ada46646cd41bd808a012c67480e51a4500b6018931104fe00b468a404f80620e6c1c881a51cc2399470485af017e378c143804e8073107c018870f0a560e742908519034a00e401e8f391e8616bc05f917f1e6e3aec889859f1d7100f62c98031048a387201cc41f00621c3c295839d0a42146438581a510b2445401e8e1d1c3231242d78d0b22fe00e47128cd308d2167434a84f51c5500f642b90d5034a00f475685af017e37d444284ab1ab100f60188665173a107c018870f0a561c341ce85210a32069401e85dd22fe186c2d981bd0be100f6332885b0f9e215c86a822307360e4438581a1050e00f46fe808b04be1a545b682b30e863b0a0d0c39b072201968938d1c807b0e6c1c48391050e00f434a82531be22d8c12f84a119d100f6018870b009e13d47004007800a00c4387839b0e1a0e440d288771ce2107c83d8e89007a001c74685af0c46090c30d80bf1c2217646f482871d2207c4027c25f16cd001e01e8e57000a39c483d8e890b26105420f80310e1e14ac1ce85210a32069430380651d2e068471c80071d2217fc32c85bb0932216442b91150ce6346c1208e110d4e081c4a5884d0d5a1aec74c8b7d037a45fa003c1a11c720014738907b1d1200f472b859300621c3c38585d90826001c32b866d0caa3844120827b1a3637a48868672800f00f40028e7120f63a240d08e390826019472b85930062157c42c8857222a19cc68d82411c22001c2e08de9214e1c4a003ce971cae44544d98d75009e38e47448e971cae164c20a8e990d5a06fc9318de9033e17f4426860b000d06fe1c883970347050c1a041a1800a39c483d8e8900ca3a5c01e82231cae32cc01881bf1bd2498c03f830f06623a640d0914f1d2106862de86ad0b2610542ff86590932473442c88570e4e1c9425f9115109e48cc5c081a10006068c36a846d08f61c543d5842e837f0014738907b1d12019474b803d1cae164c20a8031033e17040df81ed1d2217fc24c8859109e1ab4388825683db41ec7448593006207b442c91150ce6346c1208e110cda3c8489241eda13607dc0a58ce0837f07b40df907b1d1217042c9841f00620e6c29583970a4e06946ba89b3222a21642f58499213619b474881f71c22338425a824100e6024c0a2923a83db41ec74485c1033e164c20a841f00621c3c295870d073a148428c81a522fe15c42c58e991aea176435689b321763a42032c0051ce241ec744841f00621c3c295839d0a4214640d285b3017e45fc37f8e991bd20e441cb8e39067e07d48b8403d9cae0014738907b1d12164c43b803107120e5c0d2803d1a3609fc746847d0ce6445442c80651d2e16cc18083f50b863ed405f8b5b273637a43088cdb19c1019672b85930ce6445442c841503da38e424c8e9100ca104e103820b03ea384467085f31bd109fe387910a83db1c443828e9a807b0014738907b1d12395c0188c490096472c74681c505ae16cc74b81ed05f635d435f803d0d5a19a412bce990dda3a6a0f6c877096501963888e9b00ca1bac74c40658b3e1ab42de885700c7018c5ad89290c162132031c60d0c2a2504426404f87121c2c8cf86eb27ce10a201ec59313661afc88a856924710016018843b000a21dc01e8065009e07b474485bf0b26095c74b80631d1a09fc2098d1b239612cc17d8d75229a445442c85631c2219b42f54563887614ac290866e8967012c0e291cb0712) (ReplayFast.packedGroup 6 0x39a40ac8e650caa1a2c3888e6c8073001c261812e806b001c016866b000600c48b6911510b2336c01a820b1bba47dc2de86f31bf900d60188003005a001c335924522d900b60018007098621dc01680351cc211dc69180f51c3242cc06e8d54806b00b4002907b083e000c00384c310ee00c438681a5189216bc121859d04fe186c05f85d9006a11dc68f8d271a16341c2c9883a806b069400285af017e001c2618877048641ec00180311cba00f47048de300ba21fa016c00520f6000c00384c310ee00c45ca802d04863a7c0fb8df11a3a178403f90df04f212ea016c02d000a41ec00181a51c2a38640fb85af017e375a016c00520f6107c0018007098621dc38681a5041207bc74f8ded0b3a09fc2f0861a800b000c00384c310ee00140188e51005a39d401a8e791892090c68b8e0d08ee08245ca4035800a39440168e75000e130c0018877006214ac290847522da2e5488a81f710b2379419d84991cf500b600180051ca200d400384c310ee00c40d285a9005a39e42cc8475085a20143eb804f0446018c01c8e7a80c7197492f404f800a3944003802d1cf211d4001803500621664216880121aa16a420a870f0e1a06948f3929f002e162c2e885d501b63a046f28e7f061a0bf471a4003800e130c43b80050062069400185a920f639440168e7908ea369c01cc70f0e1a173c4f4858a805b001483d8e510b52001c261887700621c3c386870b034a31242ce82f51a2e1a3c73d84771d0a27a42c585d1176e3a02001c007000a000c66e802d01da345a016c02d008a001c26188770a320702016c007000a394473a804f1cf211d402284c310ee00c41c48519034a38340168d1700c637940f8863f12863524036803880c7001c2618da7000e130c2ef402d8cd6164c37e80d5005a39ec8538d48809f00147288593000e130c43b80311892090c2ce8d171c1a195c8a5911510b203546a4802d214e39ec2dd85ea805b379479a804e8007001c2618877034a000c016889119d2336462485af048616740318cbb017e334432b85bb009e3332031c41f000e130c43b870f0e1a069462485af0486167405f858b0cae16e42ec8d271c3a37d4027c1f1199d00f620f870f0e1a06947308e650b5e17642c5402d8006001c26188771d3e312412180ef1a3d000e018802d000600f40278ea2807b00c4290839100c600f4732406387220e5c031806524c5022e86f827908b10196874814702a20d02031c00708ea130c43b803100c637d45ca81f502a2390a031c031009f14841c8803d896a1d92001c02d0c0e107c00384c310ee00c4387870d034a33946768cd90b1e19ac2ec841508ea162c2d98cf1007a32ec02791f710b2215c88a920d136610ac0018cc11a1215ac0328ccd0116334412091cb05f633540fa8062811718fc25a8cbe80cb01fc86f90a719a2038c65f404f99ca17042de8ccd19e601fc86f84391b9e04b45d2403d88ea19ac2c7914b100a44543eb88590bd6159c2e08617199a08ac03f90df19a100b600380311f32339466c85bb007a33440278cbb005a452a027c0070c5e130c43b90b308b100f60038f9919b211d420a8ce50b76163c32e862f0c0e107c261887700620e6c1c883970a4e0a4404586fd0d4e302c65d8ba5007a0a1c0258dcf00f23fdc21c85250dfe042c6798cf105f610fc35e8c34807b2e94148862f07360e441458d1d181609843044039811a4694015811502e100b688a885923ed001e0028007007200b401e90d31ce900f62d4907b19ba2b2401e8e7a805b00e4003802d000a013c73a80650dfe39fc38887031d09036e2dc85cf0ba2175473d8e811bca17fc356819f109901960028e350b5200c4387870d034a01945bb858b1c1a081449f40659c6a0e441cb85d10baa3a044318de4809f00e4003907b00ca052471e81f3009e37b2032c03920f6001c01680650dfe3a9438887051d51019683d803107221c2c1cb8735173e490c5cc84bd1d4e1b445c1404f8bc2214439a4039800a00e40278e510b6a3992027c039000e013c002806511223372032cf9920b1013e01c8007005a00140278e7b00ca036c37f8e7f0e0a42aa06dc0051c6a082c73d838907221c2c06d868d0d12102c0178e8481b700c45ce4065805a163c00280310cd219b47428e0d0cce379402e87051c6a17f43758e80809f00e4003802d0062013c2548b87006a10542c7870b23f237d40cf85c103ee017466d885910ae445486a86f319a648f45cf8ebb0c161b3a02cc1f700ba078a027c039000e00b42c784a90bca00c41c883971c86082c027885123f20cf46ce8df517060c640da404f8bc217746fa905d1d7500e6003802d0b1e179401885ff0cb216ec01c806500b2013c06d8e0919a2373c20a80e70bde217c8f191991b161c2c5cf893b24862e6442786c91c49036e0038039009e016403285bb005a19642c780310e16036c07391150342082c5cf8b9d0d42201c01a867319a618545ac8241057634cc3a18b8c834300b42c780310a420e4471880350ce6334c687846921661d92073c5bb0cb217fc2c7803110b221bc2f78cdb041606f46ee40db805a163c018923919b200b42c78031222a19cc65d856d0eb9013e02c80650b7600b432c85ff0b1e00c406d885910ae445486a886d01ce1bfc0de804f19b233c433989b31976068466041bda4ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196045857d0b06195403280cd1135019602d827500ca022c104801f129d0c9620f841d2132428422390a484eb134426289fa8117016c256857d0b061954014858703060c941ee827d02b60eec045840d081e4c848a2814f04ea0b5489181708117016c13e841f003e005c20e80870e02136c44d808b06630b0c79443258afa160c32a81830617090c02d43018a96153449342fd80060e6c1c482b5049d02a6210841d0a8a02a424e40cd883e10842ab80cd09710bee0c789268487066412142f58c4a3fa2159c5830aea10749d08625093d09fe26b84cd13f509f60ca818f117509c61dd840884af052402d4243831e2432120c3e1048105260e4870b0aaa090c12b84db01161c8471b875106de063c0ca814884af155420f801f084200948c184b684873ffc13084b10486072412b855507da49cc1048271032a066446b9129138509c63a881991385098605a86eb1a9d095e26b84d313d9082620f841d04123cb42238245889e3c72121c7010dde1e9a120c751225107263a781c88413107c20e9091009e4272102c421083a1a1433e8fe883931554641841f003e1084012864109821dd406741bfa01a41e40f290428117056c2a290f680b7022c4ed81c9258e07240b4808b13b6016c4738017004a0aec0df81eda4f202bc98941bf839205a404589db00b6239c1dd9145141615d42c389a70d8a1af40df41c98116276c02d88e71416160c2ba80170b0e1d5451381ed13f249e43c989a70d8a25bc0e486250d7a1844102900683db289c50585830aea1074234860f099e188c4f5842703d9081e1f28137065d022e1f78e870412269c505853d040e022c1f790e10a26436c4de83c704ae25246e582ad0381081e1f7832481170fbc12b8243011609144fc408b8d6e081c4b789eb0a824c2444e882d0116282c50b842727a1081e12289eb0412269c1f7808b0052007c00b841d004a4da47439313023a282c1038427220a09047d742458412269c1f792791d0d08261f782570412091212bc3250e7a4e1c129c77502d1091650586bd0a7a022c9528377037a090e156894884130d444a441c78ec614a20dac6070945016e1b781c7131206d4104805b216e15d400b81c912de269c2c1857d0b0e37cc31282990c2208147ee405b877208240c3805a8413071c4c481b5134e160c2be85750b0e082415d8df302d21cf43a88a2d142e446c45490c513fa282a104c96f0132071c4c482130522150c0da89a7075a022c0b387910f8208bc102c1af1291071e0e392c7057205a20e3c575036a252439e89a70b0615f42c381c70eaa0d946f9888912de06bc15390c8838f15d400b81b5038e25244de81b5134e0d343aa87050b0e15d42be85831be622244b78625035e18447f541b592920edc2c1857d0aea161c505853f036a1cf43aa87511be628b40c3891d142e08140c18988840b061c48e82af076a022c210841d0c6a0f5c88d92c1115222b44fc878d218a1f2c0b3871d012a034c303934504d6128c10881cd0a32236c4de41b5876e06d20d0c3b70341022e0458205040e0b5c0a8857d0aea007c00b832506ce1c1438386f313d61e9c4a481c7110e020c9c390f2840f0db44d34205803e005c043810d02a6022c4ed8325026e26f474382051b96081a102ca0b13d6022c4ed8575083e161c21384e513f249e44d386c50696081478b420793d61074786808312910816224907e837f269c4de857d0aea007c00b82b90576262488f896f039225240d781cd1f9d06d61b481870369022e04589eb0eaa0dbc2be8575003e005c20882b9057625bc4a49149010e07140418ee90df61a4c3f289311996269a045c10d002e1074012808b11ce05a41b787510dd61bdc50b8a0b145a14fc08889a7030e05941db81a1061224744de93e5037e1b4427291c91ee5022e08683bb02e2151404585830aea188c289851926ce282c2c3857d1be610744f58427098e07b626d909683830ea497641bf87be3bac9908a2d0e7a1d5442a88a9218a21cc38b88e724f2022a0dec3af21f227f20dad24112390686165835d060d067e1ef8b3682b30c2c0a78304829322ec7078926825f454c2ae40f1825e03940788f62825f3c1c0758ecc825b034c06c8ecc81f73b740728f4481df2804984897681d324840c388ec81cf039c4fd861512e5039e307861112d1038e1b48d2a81b7144c0b840bf87724882045c5830afa15d42c38df30c1e27e2032c5750afa17ea031c7490e8228c202dd12d1239016605b8f90809f1154792403d856e4a8a01dc5611b7100e602d803303fe021201ac3bb261d00c63af8e1e805b0ecc30885370e39001e01d87a8800b00fc217400381f6001c2618005006a347403f808b000a41ec0018007007206940028035017e1634931802d20f6000c0408007006219ac01e916d222a2164027855f1b9e0cc471285bd0bd5013e8b6911510b219ac714403d800e000c07a8e08806b00b4002907b0006001c0188035007219ac2c7803d1c12378c790805d1a8e202c25a8e64807b001c01680310006001483d8035007219ac8b6911510b2336c6eb820922b63cda01cc0f51c2900d601a800520f6000c00384c310ee03740748d512166347a01ac02d0006001c261887700621c3c385866b0b1e00d46f181f719b6016442b825921aa00e423c8d130eba42cc2b785b31a8e) (ReplayFast.packedGroup 6 0x1c3438590e91d0a01ac1418ebd0bae074418786e084871bbc76141ed87220e5c363833f22e1076e8fc8e84838b000c6e881c51c9607fc0a68cf4838b000c6e8814b19ea080c0cbc7071d51041e0818107070205c20c0c393070a0c0a0a4c1af046503be00b84970311033e067818b0322298a067ca35032e2b7a02dc3e5026e0d7c197401780b6066400b4031905a208200bc017019e005c12b89e5002e00c402d92f1048500c600b89b113aa153c42a88af104a0c2c02d803101d314dc2ae4031802e00c420f84c3099a15844e440cf80b6052414a4063825e331200fc2a307ae4b0a00bc1ed00c6016c018801f002e0acc0a480cf01de135c0ca80e9038a23cc470911b115e14dc95d40ef83da016c0ca88ec803f016c0a480630f2600c400b82b3003e016c18081ed04fe063c17d891111fe24843a282a307ae18d495b401f83da018c3c98031083e007c26d91ae803f018c1ef8031002e0acc1dc801f02e2219c0a1818080530f6c07740258a96331200bc063006215f400b83dd056a085c06a8d9e802f00a400f8017004a076a159c3dd056a226213ec3df1ded07b69658062838b23b43a2814911e503be1ae832e8117082c1008eee80cb3f2403281f903fa079481040658116079c9624063838a0194031933d095e436a031c1c506de095c2be85870dc20f7c032805b0aea03bc39e8063258e4c8434f93ea81df016c29b80650986095c067855d1086211486090c504fa03bc1598855032a27f447081ed13410ace0ca89fd119e07b44c940ef864a03bc0ca927911e509f65088a0510aa26da0e4c2790391071612b805b04fa07b40e2874105f5071602d85750b0e1b1417a8017038a01940c788f7120a245c15281af0d7a3f8480686a108162484308900683db005c01281ec84130da488240cf8a96152450f40cda57a00b2032c0cf019a01920e4d3d324d1033e06780650062107c00b841d004a02ac93740cf80ca0eec2a280310afa107c00f802502e2158425d80cf029e039e1ee82b9081102b61dd926880cb016c056841f003e005c20e806508ca427c84b808701ce112479740e793d2259400b8025015e46e2032c065003e005c104839c80cb181c018806501ce1d54354406581ce005c2ba81c500c2007c01480250572076c043805b0392019421082b301061c1c6be442185721a7489f8f3103d240da209c44706a5102e2c185750d3218921cec9e90c2a259213ac39b04e9081622584571e3500c6018805a83df3f1c7e981ef1dc9022e80881eb209501964a18615125900c6032864500621d0404540e9832a231a045c62f011600c42a5853701d24bc410240e98a6e18bc04580310a9604bc07442058aba210c860872f07ae0f4c4bf40e9a632129c39740d586c62222045c08b015b133426989e88063035403281c90116280400b802501d21a041ce820502c6026c0568030840b0fbc39e81c9040900c6032808b006203a433e81c91402133420f841d1eea3dbc7bb844713dd0e760e4829481d301940e480d5052a019404580d50062072450084cd002e009407482bb12ee02bc04e893881d31cf496340d580ca07240cc89e50eaa01940e4808b140213340748065039206640458031002e009406a8f7b015a058c102c18f0409035603281c9006203a4832819913ca022c500801f004a035404d8fa111e6483c32280ce81d301940e4819913ca022c5008031002e009434582bb12ee02bc266809d1ef500c603281c9073a00c40cc89e48063152c1ce85370062130c2ae80650c5e210c86080e8873b0e74032868d0d124ae21facfe5200a07c47e8439d80620194346868903324b1c0e489e50a9626642618537139e0cee95e89fc864b26b44fe8a10840b2794479920f124d00c603281c9040a0acc3468685083e007c00b841d010e19140188741053a263a102c74112a9022e03284d900ca072404582050e820e72159c74113dd081603281c901160a5439e8421083a3fa434092c68117022c23480650cae107c210841d056608142a2833b1fd2127433f86812132428483290a5064a16fc1fa8c4900c10ace0ca82b28413021c10443f58b2600fc0fe8352856714dc03281c911e6152c045833b0566181c31088c307664af438e433b89b20192159c065083a127c9d0827d03320acc46a408b88421074261808b1fd20cea1cec19511e50cee269819511ad0ace15d83b927c9022e2ad808b00ca188430381c905f60acc45490c50a6e1c741d982f5831e23ea159c54b00ca18bc98c872f07ae191447f40a985024c62045c19500ca1a0433f86210c0e0724045920f01520a563a0874d13c902a603286070c420654045867f0d02483c14a853701521c7214ac4c3083a108403286070c4206540458545093a025433f8681241e072444b889f21821f04159897713ca0a54750898e85670194317854b01d31cbc1e683d70c8a260a054c3a90766258a045c065039218bc47988c30a961d0429b83b30c8a1c74463889707ae4b82032c05b029202a4032808b019b160c2ba8421083a0bd415940a98afa160c32a808b019a0cec03280a901d10cee032857d0b06195404580cd0c5e016c17d84d70e8a152c13e818f083a10842a2849d012a3fa430380a9067623ec43d82ab0f7a21f41bc837104690cee210841d1fd202a430388fb055619da13ac003049d)) (q (ReplayFast.packedGroup 6 0x1d5c75283ef05ca4a5c22140f5828e00e403680f51d12000c6e08e3d0a560e2428c839701fa1a5c3458e9f08b249f4021804700820c0c6bb81711cba126c68f82e302ca11d454240fd80da00e407a85210722122477680fd1cba011c74480031b8238f429583890a320e5c0a683031aee05c4171814f24fa12e20a7cd97010238f41c8870b072e10ec874845b1d4e0d0440b8819063243048628b01183e307454093190cba34ba07ecd971d12000c6e08e3d07120e441cb842500fa43a40a68ea706820c0c6bb831905c6135460e40f581ea000c6e08e3d071214841c883970dee051c87481591d4a365c2448ea7068212ac17283191aa205e458040f58006370471e838907220e5c73a86f7028e056475286eb1b2e0b94753834109ee0c6460c40dd800607f40f88da8817302e422b845119b102e68988ce080ff000c2ca85911b9101f67cd87b280f3074c7448ce5089a39d203bc1fd03ca37b203acded1bca112c6f4403f800601d401f8dc480eb08a41138d2280df000c1cd8389049a3fcc13a406d8e0a00e201fc22b1a0100e601c807c800b00fc88a87a1000a1af40db403980da3a1403a8cf5089e000c6e880390b2a1d648e240398072000c03b8dd080db00e40018dd100da01bc75480778406178a036c039032e00e403c806d1d36115c2f1406d807201dc05c8d8500fe1e8442c87a30fae01b476184a91d7a03d424880dd1a6503d62de80031ba2165438785ed1092195c8fd8eb681bb000c6e8859508d2123c75b822d170102e60a7803880f314841c880791dd901fe0018dd1071e1bfc760407980ee01b4761803900063744428856f0dfe48947608d850b3e44bc1c740778a420e4403b807909561d9203ec06f1d5101e603a8cf51d3601e407a8e2a80f33a6c03b8e6d00da3b0c65b870f0e1601e46998b9f00fa2e54239847508d63adc12389590c5618a46a98b5910a216ac3408ea92612368c7608ebd11421ab42cf87250fe2215c07e84e309e6137a03ec07700f234cc0018dd11cda168401f806d1d861c3c295851908d2126c23082471aa6445475488590b7a0d4c2cf865727163b0203cce9b1cda14ac28c8095093a223a03bce6d00de3aa422a8cf500eb054401c406f8e0e00e2036c6f30073392c0368cf500de00e4754807700ea000c6e8859503fe00cc22791c510b21e8403e40778006374401c8ea900da33d403c8077094a3a1203cc0391d861c247548e4b000637440368cf503fe380418681ed0f5a11543d08e6d1f1a20446c2407780de498a01cc24300de00e472580031ba201b467a81ff00661bec76084430f3e435418691411c0101be03781db002e01bc0d3870f0e1a01dc75485d500f2162a03ec2fb036d01de0018dd100da129467a406f861e392c0018dd100da33d40ff803307220e5c700833f067a490c03f40399c96000c6e8806d19ea07fc0198391072e00e4187806f00ee380419e807d00ff3a147f387ad0f42110c76086e505f64ea475440778072392c0018dd100da33d40ff870f0e1a14841c8807700fe01ec0ec81d51abe0614742861d00f23aa42278b67017a2b3a03cce4b000637440368cf503fe0e241cb85a50b4e4124760904705ca2dca037c391072e0cfc03d83408073392c0018dd100da33d40ff803900fe01ec7428da300de189c761406f80fe3a1467a80031ba21bbc2528ea8807300e4761806f00eb467c742406f9c02173401c8ec31c96000c6e8806d19ea07fc019870d0e161b9c76084430f3e43545288f931b4601d46af86e104ca175c75e40399c02015c72580031ba201b467a81ff00660c5c2e587ad0f42110c760803900fa3a1403c91c28073392c0018dd100da33d40ff80331c02015c2e587ad0f42110c76087b123c60c5c6d1803900f201bc7424079a1b2411a037cda31c02015c0018dd1006606741cd8521072201e46af818501ba3a6c2548ebd051e09944be8aef17de049c05c800c80db392c0018dd107360e441cb81751c5607e40e2806d00e201bc6af82851c02368c19e825d19ed071672581c504ae000c6e882e50df63b0212bc1c50006374472581751c5607e41c483970df63b0418292650fce36149338e6c838b000c6e88e4b02ea38ac0fc870d07121c2c1cb8ea904fe43a474285bf05f60a0c37381c5060a3a6c33a844b04ae30c470092870dc10bee0018dd105ca1b9c7604283802e3aa413f90e91d0a16fc0018dd11c9605d471581f907120e5c37381c519ae0c1474d8e6d0cea112c0238c3113361aac404911684ff3aa4725817507220e5c7618709050609fc17ac14706810a562f0885084ff47fc73685bd04fe000c6e885951c5607e41cd839105c63e3466b87a11d0a216413b85ed224e19d474d42839d86000c6e88e4b02ea38ac0fc838907220e5c700833f062e49946c2830305c62dba0e2c0031ba216540fc81c50f4221642f68f090cda39b445f8eb6838b000c6e88f8d24ca36120bac2831c020714725852107220e5c0ba806d00de357c6d1833d030a422a0bac1c51c96000c6e883890a320e5c8ea8175010d0a0e0e28e4b000637441c48519072e1e1c3ad81759a66010c6c2830302ea0b8c0b28a4a838b392c0018dd1073614ac1c48519072e07148c881e71b0a0c0c70082e30f0e01c46a08d3324063adc12a84a3177e39b213fc14d1b09095e0018dd10b2a) (q (ReplayFast.packedGroup 6 0x16142bf8577034e06a42c48f411d923d7c13f8287006600ea13fc1a71ea606947a6867f0cfa3da47b0855b03d6251a06fc05521fa0eec00a8023015616142bb80df0c4a35bc26c8f4124fa3b22075c0331ee9037e06f80f701d63de47a284b1034e03ac7ac81a9050e3e0412f8987032a231213dc1a903560ee45ab90ad073d07861dc80150352069401182bb03c22d5a132c89f11461f043fe93a706f20fe2124c24904ca242213ac5850aee1e4c1e0862316ad09960c988b684bb04b40c3861111f104b630888c081f704b407d4257869a0d444d74249831a061c46841d1834e069477488bc8003165484d81d110b200049424243802a008c0559277015d08ae30889a884530194495422785960d7c183421b8a7a1fba10ccc5f04320664623421984322c6c0c78c5e8433317c1ef83bb137e315c62d85330a92086c10c88450aba133462988390181086e1ef93228433431462b83df137e27f460e90e124f24c4c2898c5321961224984808d1796478404441f985c24f82062c217013e031498a41f18c9a191c01c41ed86320c5480c41db9f7e0c5c7dd41d9a69248b202ec59300ba07dc851832a83a7432c1c08172839f073c3a687491721073e5d7874b171d06de3c28fcb093d040626e854909f5005e00b81008347005c328419d802e36020cbc0170435061600b8ef082eb005c6f34159802e494a044c0170111053e00b921c81fb005c68640f5802e18f2067c0170c09030600b90c68173005c86b4085802e38ea03ec0171c9d01e600b80c080eb005c3244071802e36da037c0170a4901b600b832680d3005c404405f802e186a02bc01719f5014600b8618807f005c10c4039802e162a015c017005500ce0399146800f0d8489d400580721bdc0038003072e0e240368305007200cc00281590722051c19e80570dd636847248dfd00d20612003c003072e0e240368305007200cc002803f000e05641c885190dd60cfc0288057028605c402f8a4b032a2dea02bc521072212240378fcd029e3772028c39707220cfc0018389060a05647248dfd00d2015c5b780511f3d015e679844f1d010146001839707120c141cd83910952490c75d8dfd00d212ac6ae828f04ca2d82003c15900060e241c8870b072e001c028924310a20cfc2b781470172489418186f700be2dbc0428b7f16f2115c3688e9880a31bdc0038391072e0cf48cf815900a237746fe8de91b0e115c18c8ccd00e6015a028c00707220e5c19e919f02b2170402880b900e6015c7e68f9f1c91015e001839707120c141c8833d00f22dba028c003072e0e241828391067a467c29084892516054c0288c4b244a4bbc2b7914700ae048c4308d8907de10243aa82bf04b2073c3d7913700de3f34724806906b501be5c5818f159501a60018e491b9a0b9475f400782b21794001807503a601f48ff86eb028e05340ba844b1c6a3a046b88e7f1b763f34003403f80da00cc0028159007214841c88eed02860e24001839706062dcc37b805e800b00fc002852100d201ec89a90db113500fe002803900da00cc8fc85e500060e241c885190e160e5c01f806f03a60cc437b86a1060a1d5c37583ef00e201440a19231086a0d042b78491223e05cc0914071800601c42278e351b76067494c8d7080e3000c6638cd51982080494c406f87220e5c038806e80f3499402f403f807e01c4002806d07220e5c037c147032d00fe002803900da00cc8fc85e500060e241cb8dcf06621bdc182843d019e01bc5aa8078800b47e42958521000a09ec6b44005807201b401991f9071214841c8870b081200fc3ab8005214e1a2486581d3113501fe29e861e800b00cc01c86eb036e17940368dcf07220e2420486f700fe000c1cb83050cae17b442c911503460b0c5b98b8d00f203f407a86bd2272001466341a3807200cc2f2806d1b9e0e441c4840900060e5c37b83050dd60e6c067805f00a248c42b781a31b3d033e5b8819916f500fe1c8806d071210241cb80390dee076c0f6838900e24994036805f00060e5c1828039007e1a540ec403f871214649328171072201b420480030736148412791d5007e051c5e18489019d07b6385875683b71bac2ed82f5225507668fc8da6838b011c21a41b78b7a16ec75d419d800638d41008dba832f49541a09134830b0c545b74159800606140ac8db4830b000c10081f51b5105d674b8e391b2a1e246ba4159840207ac6ee414f8632361a042ccf30006331c66a8391072e333419f81e710d500ce042803281fb0fcc72240f587e638c2042c701007101e60018e051b5e0b94710405f8006017c6da8dc905ce358202fcd7f05ca0ba46b5403f800600fc6d78d0b045a3862019c06d007200cc0018dc11c7a38540fc838907220e5c20483f30dee0c1475282e516e100ce0018dc100da38f401c80f519ca07fc019805f1bda01740428079029e3a9c2e580fd0f59053e6f680031b8200cc71e81ff2486365c18a86e30f523a92042c03900da03d402f8ded000638f46e08ce503fe0e441cb81ed1d4e02149218d97067a0922042c06d1c7a00e407a805f1bda000c6e08ce503fe017401992191ce9017e290839100be3bb471e91f900f1017e14a80031b8233940198e3d03fe39d402f8079010a1dcc07ec7a108861bdc752407980063704672803303fe1c2c03c86a10dee) (ReplayFast.packedGroup 6 0x1a7432b8577034e00540cd818313020af43c98937138a272c21b81cd206640bc81590310bfe16541008427203e1b3c37690348353066414382e5099a27143c98dda800b00140d489dd0332288a0d4c005144606540c788e9123e056c1dd80f107be28bc50c8a0d21fa1d0426e851923b64384086807f135103c60ad83bb05c500160f280f1000a06a40c981d107820a143ab41a983ca1cf407880050b0a15dc121898104ba0f043c98623138a06a43078541012a49ec4f0828580d60a1a12ec00505c9090e0028183050d079600282e5000a03c412185850aee056c1e087930c4605a40cc8169138a183c75b82c321f903c616280058b0a15dc002840507760ee431281e504ba0a147ff80b5096205a43a484d701e242a2142c3b90776090c0b485850afe19542bb862501e242bc0ca828484bb060c0f2c5770b0a00141dc8625002a008c1dd80ab080a10040d381a50486097440d8c391f09001612a81e5064a001487e422d880e08b2192c15d02b60b8217ac18f130d079612a83ff03ca0f6c1f083df07ba05a40c78923034e241c47a82f511f9095639e82438e9205a2116c1a702ba43f42908e01045a12240f4834683f70efc08e8243262506a60d481a5078209520f7c74d0e82278201bc1a7034a07bc0fd8036862f4b8c9978732862b0ce419a839e81b7036c244430d8c2a485a185c2b721f5014e1288053093d0c06086816681fb0d8407e41fb852207ea0cfc3b7033d013e228804e85f7095c76a4119a14e04620d5c299035500963a2802485b7154c3bc4071871a01c2163c21915310ace0018db4845b000c6e8402d8e9200b2112c22d04490a561d882da84eb0ddc163425f8532441a063c3cf018d03f61f180fc8233176c08c419781ea065a12dc27927b109261da93b683fb0ecc67541ab8766398a05cc1ab017101c61cd807083c3085c69a40f78356069c12d40df81ee07f4124829104be078497b89850aee16244bc86c50d7a1d5406f892e84bf097c4c08199130d097e14881a921ba0a1a124c0f703fa0a4413a8249052a262c157892e8493097c9a0824884bf07b44c040f783fa03dc15082b281ef0a441dc8b5705f603dc14e825f07be0bf647a818f128d097e0d3829104f6103c33f86951d22097c6f442fb85460a744a642e3835206ac38583e1073d0ace14e893683c30b8c17e81a70566078433f8034852b001417141fd852200cc14a41e58b0a15fc1f091a88077069c01d81e5203607ac83541e583ca07f481d41fb834e06940f781e503f63bca13dc27b00650bd631a81cd20810b0e14389dd09ae0fa41f682c285cb3a3c0cc92e681bb069c0d480dc85c30b846f742e387ba0ad413d42e1832a063c45b42c393c226044ee801f8a96007a12bc257132a0d3c4c842959e260ab4152895e850f0a1c484819912310a1e0c7818d13ad0a1646288e90c6a23ba06ec3eb01b90a0e381807684ff1d0442a425b86ce0cfa126c1a703560d9c3d2422b84aa1a6412642298356069461641ed832607460cc88e2837f06644d1406b82ba01aa096c12509f50376321828680d71c2c1f690fc806703741b58411025a00cc1c080dd035606941b5830507ba069c3aa86f500ca01ac4978299129904b601983df01ba0e040d581a506d60c14181812d037e069c0ed86e3082104b61b581a7034a04fc08e92c70dea019409681d083b708a40f681db1f7907b618e81ed202108a682881ed1f7d06fe01980dd07b624d41c081a7035606941b58305114e01920c5c1a7034a3f94717905281bb037401983dd07c20f7c1e2822b037e25d44ad88f912ae25ac49583af0592055c2a985370e82073438d818b112e43043f5825b0e5d06fe115803307ba0f8411489ab131a06fc4a94229876608ac06e803307ba08a44bc892f130e0b240d7834d255a078a114c22b045207340df89a30e820a4c0c5c0dd0066069c80d83fd0316405a114c22b00660f7c47a894712661d04114418b8456037401983dd07c20f7c1e285850afe069c0d287550dea1954032818b11e908ae06e803307ba0f6c1f081a7034a25744e0899112f624d44dc8293035e1d047f28fe107fa1bd4032418b8b0a15dc31281570aa6062c13f89a9045641b213fc2c904fd062e0358971031618d483b86f520e509fe1d785850afe15dc2c4821327ee1fd445488a303c60ccc6f9422981ba055c1d78033078a0b2410987f51146078c4fe8a0683c714dc3a0817e837f069c0d28293039a06bc7e240dd81ba00cc1ef89010d7a244a06ec18f13461af4503403386de00cc1c4840880ef069c0d280771c2a36bc0f58dd680ef069c0d280dd00ee37020c5c96b0e9225c2096c8f50316251a078c1950259037e0d381a5037d01ae0d381a5045100ce963803325ba100c0d381a500d61c04032406b925618443aa894c8077069c0d283f4806f3bf40f490108067015487e83bb002a008c05580df006603c47b180d31f2e005493e4033a1fa0eec00a8023015616142bb81a7034a18946b7803301da13647648061202600dc82b87e700d500de0d28061006e005401180ab1e8235bc2c285770c4a4a0c01d406ba0be07ac61c403b834a01842d081a7202611a432b85850afe15dc2c4905b0b9a01ac01d867d20be07ac209406b834e404c03581a500c2168432b81a904b20a1c33e905f03d6111c0f1403389b2)))) (q (q (ReplayFast.packedGroup 6 0xf7c0324287831e0972142c9cd028a265a12ec25d24f2269413d8a0885070fa4028817c84f714f40d3425d8e7a09742a785511456094c48d425d8e7a151409d89d90e8628ac1298257831a246a0a2c4150836106429e86bd028904ee20a841b082e0eec870914502e228244d289bb021a0ebc35e82c9027620a441788310ede13ec27c831905dd065e20a841b083214cc0cb424d83f62452121c741141d08f639e81ee846f1d5c0b4422d8a8227da114c755033d07ee1ef803323b507c6299841508363c14086874109d220ac2ae41ef833e08ea018c4150836106401841ed857649fc77b41e78a7a13a20d2c41b082e06920edc54102e906fe39e8868806314ec240803109d105d620d841702e906a61f68064834f105420d89fd0d7a461a0d2c0df0c05068e21a8433001e08da0cbc85d09d1062e08a807c830b0ea42a0874b082a1064267860f08fe34420bac0df106613ea0acc89f1046121a0a7c41b082e1b4427f414b86261d820a2d2950a2105061db9196827713b428184f0820f0b2c1b0936100560cba057c23d015d03f68448f3b03e640ea07bc21707060b44127830b0096005207ac3cf039a0a7413340df8832106c3f740dd9622063c62240178aae117c2a2805701ba0e441c48489002e05c206ec15b020e14ba06cc53d069a4c02002c00503e1005e0028016819f00140d140c1800a065a044c00503090216002817480fb00140ac4079800a022203bc005029d01b600280fc80d7001407a4069800a033a032c0050181017e002808480af001403e4051800a01e201dc00500d900e60028068806f001402f402b800a015a013c005268d008e0028050803b001401c4015805600160118005034e00540d280650e020072011c36d004e007439e80df0045009e00e8015000a0a0c01d4023803a1c0c0138995003a1be401b8015000a069c0d292490046051403582e90dda0d9c7e28fb71fc60c744d7406b802a00140d381a51fc2405c0f590688077007400283fd04f500de00e8015000a069c0d2814b006d009e00e8015000a069c0d28027006f1c0c924402783da00740a28703004e1d3c00a800500ee0fbc39e81bf074600dc0cc81a9145100de0a58349003a1cf400283c100d605c45ab83c50a62181c97540338a261222013c3ef003a07ec3ab401d800a4b1c00e4023802a00140d381a51f4a3ea40f58fb0803b007401380df000a03740114027803a0054156801d002a0a744c0401d8076009c00e80f7006604f400a8005034e06940c5806503b6050401b82570276008c72380d8828305340f3403b8076079c00a8005034e069401180d91f721bc40a59248806700cc00a800506ce008c0c540f7802a00140a080f7031505060a0803b2422008a0a0c14103cd00ee00a80050e0e00ea0f3c015000a069c00e8027034a07bc1148023006604f43d381e7028a1bc492441e7802a00140d381a500ca1b9418482571fa6079c7d6422983de008c0fdd211050d079e0d2830903ce0ba40fd41db800a069c372834303b626bc3a689b883cf005400281a7202e079c82741fb932a1d344d141ef802a001401d8707031507961eb90d081bb037406c41d18c223d8a07bc0230eea0362019c3e701ed00564a38015031e23d200ac94703a2251c002803307be0ee413d8409002a14842448195117a05048ed41d1833224da07bc6dd01ed03662c2857f0aee162406c90e713ad03c676b90291fe207a478c40d98e9a1d244ee406b82b60f0487e402383de4e1200ac5190a3643f2002c00500d61d5403580d901e2036401180151246063c51440d980460b8200ac00500d6008c15c801505ea23f200ac00500d6008c2c485770b0a15fc15d801511f2063c6fb401583a201ac1dd802305fa069c00a801d228a241c0e681e501b224643a080871df5079603583bb02b600142c485770b0a0ae42bf8db905fa069c0d28f891a7607ec87e83fb1f1d074603583bb000a008c2c485770b0a0ae42bf8db905fa069c0d2818f017a45140f281d11f110796002806b0b1215dc2c282b90afe36e417e81af03f607941b589a283f7069c00a801d03fe079c0438ed283cb069c7c781d1839a26e2011c06b07be00142bf8589034a4f042ab8489004606540f281d1117a23bc3a090db2642237437088cb11921b440d7900e83a30f7c0ae81d083cb008c0ca800500d60aec9e083df125625d44608741077608b43164023800a01ac15d85850afe15dc2c48df700d60f7c2ab848902ba008c0e8c3bb0c5a43f428c814102e1008e0358005278228a4002806b0576005401180ab057250344c3829108020edc47180990a86268c10983d7034a0a547a781af128d066e29b833a80d701ac0cc828703062604002819b0eea278497889af03de15fc0d3858913a21b843689045039a24da035c06b13ae0ea40cd800505220a1c0e88e9d14521d0c0d441d1857a01ae4eb819b000a0a4415b898705ca0a1c1e0806b140e28a43a18287128e275c0d3824d13723a540e6908f20520db40df419b800a0a440cd81d1056e261c4eb83c90e7a0b94143879313ea281c2a0824d13723a5484781c1037e1adc08e822883a3066c148800513ae0ea43a78a290e7a06a64eb83cd05ca0a1c0fd824d05f626e41fc90b91425066e0cc82e5050e06a40d280050d42018412689af0e9e278445986970d16) (ReplayFast.packedGroup 6 0xbee0c7833505f50cf609d911085f7090419d8af915ca2d045a683b304261d0417d911124f2025458489fd113e1f0411781af15a50cee1dd93e506de4a74920433585ea0cc657c8793167209045a682fd25962d2a17ec741099a183c00f4243a20627f20f8cc7717f2063c0ca8b25154607c45e782fd066907c663b81951546063c592879318d213345fc824303e231c46cc933f00660cc219cc09f0a2a01f403c810a8663066c611424384860cc45e7932b066b005c634433198f2135c1218793078231a4307801f18f60fb46ab8064865f0ae4964432b877600361b780e680170034005432783062c92192c7c701e90c760ee857b0ade1b149434175952a2a241a68a54802f155c95f8545002e466c0ba81d2820f0ef40ae82cb026e0f9499e8e770112041a189c20b272d0c2e53c8a95039a295211fc36f0ea22fca11cc239047e0e7a17ec1f126550bee57c8b3926562b9217ac3df00ca0bbe08d80a31e090ba6386913c8017002c413400d80160032172c60f23d90b8e29e86bd27c10b86109829704690b4631a82878c1e133c151915f0cee0dcc1b890cc83fb0a5c10981fc80d71b04361806a850b0ecc6a5427b8e7a1d0c3ba8ca883c30adc0f041f18e7a07c43ba824284af0144231424d8dc6353a121c7490e9a31e20fdc2a103f508f61648d3080cf4cac0338c98847706b42db422d87ae1ba2107c7410e9232aa0acc74f02b107ee1568b6883e31d043a68c7a817f02fc3a8816883df1ee410741ed87c21d4459b41e78f9603d20edc2cb0429069e81486db1fe106963a881ee83434c7c89a807b23b1065e1ee83bb06de438493c811d26264e64289851700424e8c948839323be49aa0c8c1af069a3fc207bc03701ed00ce8f090e12626047428a809f00f200cc1c5810b00f901a62aa87370dae01a20c2c36d1cb505d6050807882b33ee432086d70cc600dc06085f90d45053e15a80e281bf1f643e283c705360734875400b8016065406f8158828b0d9485b40df8016150c005815502ea037c4198a15030e246c0a28a2b07be155c24490db024a053c4dd4175828a28ac2a78a1482d71cf47238168828b05140acc9d90326002a0a2c751253605a209dc0a1014a0052046d18509dd019e41c8557002e432a018c21303c9005e06180168017002c0188067028a152c3a0815913e6280c29b8415083205ac266855d108a207c3bb8481011a04ea0b5c19913a5056693c899f04f6280a0a2c00b142904ee20a841b03cd023604a908080cf00c40058067011a09044e9408d83322852033c00b143900c646f800b882e002c03388d3027622e40a2808d11e248447ff812500621d4474184b5016902360a2800b027622e404692f111990516005806711a623943a0874911e24a6c475413b8016063c4724031801600c4472854902e9019e005819911c900c6005853711c9002e005803100ce04ec2a4822d082a10640cc89c7099a05140ab81590aba14144228961103e0f04996848082b3242c39e87410e92278c3ba89de828b152406f81a5108a1b1c2ae818f047504ee0338031045a27dc4ec8185144a05644b68615013a05143a1813a82b30f040c28a2502e2144c0ac813b827628aa0acc743011a26ec86d8256828b105420c815927fd04ee3a7877504ad02362a7841b082e1b44936885480cf00c4116841508323c1404a806713ee02342408487099e1854512896d2536028c04f82bb14560644056854f123626ec0ab812b03b5023650484150836207441090c1105a139c35b86bd04822694515864b03421cf442a89ba80cf00c4782822d00ce08b409d808d09a6279a046c549011a063c487408da3b6144c7828415082e07ec1ef90cb23ca0494098808d02ea00540268e530956393209dc5491e0a025420a841b082e10642668481103a208440f88310fe620b4422810102ae139c2ae81250d6e1af439e81fb0c96240a033c549012a105420d8417083227c42668481103a20c43f984fb02ae04941264031845a105420d8419021a047403381ed012a05ac09d8549006227c42668481103a207c3f9884502ae157448a823d048500c609d8549077608b420a841b082e13a40cb88290eee0dd41be8831108a2c4c0808031034e1574266899c80631054116841b09d220bc3b7873d0ab6451401889b5133a0c64644413b941227dc4d2803104f6133c39e8a2502764b7c2a78a2a80cf04740338a09134a276413d873d0e8628ac129891b02ae15440a24067823a07c4086822d0a92019c142819913990a162a484150836105c27488290eee20c44228b130d8e08ec12ec4cd0ab908ee39e874d0e82242c3d389e283e327dc4e389f104ba26720f6c11d021a07b44fb89f1133a152413d81970e7a1d040ab89ff0476243a0f6c3bb023a04341168415083607c450489a509d209ec35e882d0e7a22740b4889327c225b430381ec83e31334143818f0a9224540f88284850f046c161422d8a6e08b2142c241124909763a6827a832301e40fd4145941205144d2406782ae0644142400b84ba0a1c0058915257e066416189cc801709741439279257e066416885370a92105420d841704f6051435e855b09ce20a441884fb00163a4c73e8e6709224a2c69480e519dd002e20a841723fa393400591f91bbd002e20a800b0dfe1bec72c80671c590b464cb89030587)) (q (ReplayFast.packedGroup 6 0x244908447da6ba08c2179c9fd0d7a04441794461875e4e4a16cc8970f8e1fac2aa91c1059218bc2308c44844b04ac9be8636826704cc9ef41f9875e43140fc41f7842618440fb41b588ba10940da41f783ee0b64112847c83ef4b4c16e937f046107d680584071fd5042e1c1810a820b004c007813c8123024408241f383ee07cc0fa820b1df107ce81c81f31e6507de8438f1503ee408a23bc47715cd121e5738477161506fe36381be89030d9c8b7447f96f60b245c5447d853241ba23dcc1518c207345d84479a55e22b223bc1af15a911d616485970fda1c8c3ee8d3088e706bc5c5446b87ca45ba234c35f08b511961e6860081bf037c1a7829b0ff245ea231cad5069e2c62230c3e727e1116e165939e88b3060c5a84443898e3aaa207c12b081d10fe3b484fc887b02f497c4439a2060cca21bc855218618da219d1d3261110be31a80a8885b150430782d101a649ea215c551001910a641a87cc884317e400e441f8e9a1d24636441da38e102a0a4c0950291106e03586a288331d245534417876e451220ac7411589104e28784fc874b0a4c9a641c78e9e071a10ec21d07490e4e1c98385060d103e42a86d12569102e153814888070a940a444018e822baa1fec74d05fd0fee3a0874d17a90e961f1919681ef000c07b43538e9a0d4a17fc74115510bde29a88250fee4a32172c4cd0a090a3639f828c80c70aac03140df869e037a168c73f05a10b4e2a082e48317046c0c541d385a6074a132c2ff05ed05061ed8140803f1d1400f42558cae09520f6c3b703d907ae1d28264800307ac00043f98e8231d21fad30917890fce3a08bfe83a7074c5fe82ab1769074e151829717a5024e865838d0126074a1cecbd5265631ba169c2b105420aa45dd405d88aa017207bc21701ed011e0238436807f1ac401f41d581163cea07bc1d501ee03bc1cf40f785a6075c07b43138a26484a0f4c06106263c440f4901e862707fc6de40fd81fa0c4c78c81f720510e6e289851f09450e463a08ad6871f1d0457f437d8e8231ba1bcc74118510dde3a687410e9232021bac3bd21e10be617c830286e317dc060401f89ae007a1b0c5390a662a82053c45f09b212da029c0a700a50d766a7868b0f4d0d6e26b84cd18d90c4e18980fc85ef000c17b42459e5a013c122909081471a6426d40938a2e024a04fc09f01450d4e3a08b2a868f1d043a48b52807f00fc1cf43418e922ca2198c4d703350bbe266819a85bf152c0cd425b802646f20d9d25b0d4506c616f93f68147028c00a400b836206cc005423584b60a3a031c09d0c2608d2006c0630682069c031800d05de2d741558bac85df0abc1528be4834f0a44964400d8682018c1dc81a705de30440068ca7055e2eaa177c29d1755069e0d382ef03060cc2177c1a700c60d1c14e82ee868f065452a4331831e065452042ef832a29e20d3c34105de0b0c1988b49017e069c608433186820bbc161818f017e0cc21a0c06303e20ab45d5819903e307c463b818f164907ee3a786631f72190436b80370d4907c60c181f080a30fa410b83c10622036c141805100f248dc86540db8262045406d41f180c607ec0f8427b87be09a63aa9128849b45a4455420f800a09320cbc5731ff505d631a821304d2225a033c36f17e5018e03383ef00c605d40cb8abb030e060c5a4419780ce0fbc03183bb001a05d403383ef00c62eac650853d02d2329c39e824119520dbc4448be30766060c3088b490e3a225c44f90c10f824c643178197187606bc0a49355012a444464c419786de22241dd8197023a4c4c165900882eb019c1f78063031e06540ba8183148105d613d806707de063c03183bb041e05d4059800d0a6e2d2c05f84d7019a2b92107c73d006a083a13dc067032a063c0ba8241148105d603383ef0306018a033c067068205d413d43418332019a0bac18302e90c9e141851d022a43fa033c06702eb07c41a0817504f706345a44175868207c4193827b03262aec6088175194200cc9788c3b211e3162193cc1102d208dc39e83ed03262aec193817597c64cac0ba4341833207c219fc4d902b10cd61f6832780ca0c461e08d56817f0dbc444406798ee063c193406383e2018c6088067157605541da8187169202fc5f1821301320c4419a8ca907ae304410983df06de1d54114924118760e0c5d5916f035e316411782c924b90cd61ef8e170ab23ffc62c80b70ea61cac990862f0f6e30ea188c09902d2329c39e830ba1da0bee8e38840817f0ee405f82bb27c902fe60880bf19520f7c0338abb02d2329c1b7873d0c6a2eac17d92f118b10bee1eb81cd0aae01948658489016e049413587c70f9243143ee88730d6e388c61d82c9069a0c7a033cc1100ce2d2417d8be307662f8c10980bd07760dbc1208ca90aa60c2c3aa9129228a0e2c62c8bab273207341888c3a861705a4653873d03cb18d40f242fb9822019c5a481a7817a1e4c64c824119524b2c0b48ca70e7a0b42033cc1105ea019c5f14175802e3262033c3df077644a439e806680c7063c0ca82fb00c629a40ca818f14820f7c1b783350eaa08a4963840d15120e0c52a916f035e0c2c0ba81a70e82156c55f85590a160c5c346901e866b29e455e825509ae184400f823f157d018e1dc8a4114f214dc1b793e524820aec39e8751157a2afc26b854b00c5) (q (ReplayFast.packedGroup 6 0x3f4978829b03060024006854906de1d5492083a1033627f444b889f21821f040d4885514e2293407681af07490a6e006854900f62a3c0cd84d3155903f600692f10a92060c00480fd13fa225c860829b10aa29c207ec33101f908e6006830725e208e217bc199150508e62528855115243140c189fd001107fe0cc81ff14c501ee29b807a835306a4534417d8a9208e203dc07b031e0b5c0be9279095a0de425782f7001a152425888450aba13341bc44b18f7a06640fe8ade895f49e498993a3004204741b6817f020912b616b82cc894f06540cc8aa082fb01ec16b82cd14750136244804d02f912960cc8f02882b06645954307832a0664554424d849a215203dc2d7059a01ea07ec195158901ee09e807a81e30ecc8db407b86d20edc0c781ed060e1d540069321228a28cc1c580fd0d6e03c444e882d00f6043487a845a80f74e6c03d8152860f063c25081ed148a00b44508825082a0c1a250c1951469116e0ca8a3e882b152c20a42cd830600220ffc02d154d075626b8ac482ff04741df815b05960f8c0368226827b0db408e8f0524f24e8c010845b020b475494840f190e605fc51a407b820a4dec07882cd00f604f2045c08b03aa3c62045c08b251e3fc2045c1ff0116401210ec16104391276989927900424e8c09e449b98de215462143f9a18209fa189c74d07f103f66fd80fd0932371a0bec17d091246f4745404d9d160134189406da45201b207ed0491bf503c607e929f01e104be2a484d7025e446a24cc5730ade1b82217c74116390d56385855506a910560ca8a4687eb1d2420a43f38ece00b21acc5f70d0e1a4c1ac801c85f7084c14c82fb00590de60cc8375831e2c821b0c213052628f21a0c74d06810cd60c78b28865b18441d9842e806318d401842ff80120bdc0c78aec85ef00240c782f503da2bfc2a5838f015e49e408e8f0515ea025426682ff2596041c57e8af915de183c17b827e85ff49e457a84cd0a0a2b6217bc2f7115d0bd60c7819915e109f61db836d023a09a41968f04847314dc01684d12579041e8708519023a056c1b483b707b60b2c056823924b102be0c78195146d023e9d5808f015d0336317919c80cf1d341f94009801206640338107001206640338beb05ea06640048067019a041e0ca8a6e819b00240cc806706762faa033c0cd00ce065412e82ff020e08a477583df26421cf4006836914ea29f45388a7f0c1e09fc45490c522f203a67d182c280cf03a4019806681d32ed40748bff0a9603345fa84cd0e821412074c067000b00cc00240cd819a0654074422186ea0b0a074c2291dd60f7c990800d0a921cf493c8a7f14fa135c29b82ff020e29c40978854819b49e4033c19514e50026033800903320334110827d01d2066424c427d8012019c0cc80cd269e088639e822109360dbc88742218e7a09f41bc40cd80ce00240cc80cd066a0fd4074c3b90ea25032066c0cd001203a40ca8a8e81d30024110800d019a0d8426b8025115e20942a480e8819b019c0cc800905ea0332110c0670012066496580cd9852308c99f853707ea1e4c61084cd0aba4bc442191bb182d019e004819904421cf406680670931126e613874518510336110873d0eea088424d8009032a033224dc27b04421cf400481990eea0de2110c2210332002424e849b047e0fd224dc22100120664120849a893b3664110449b977a4cac00b8c2085ab1acc16a42218936002424e8221032a297c547801f151908861b782bf044112762ab849b07be0dbc3aa924107061204134800d0012432c05b819514be2a3c5258a810426215486780f4893700240cc8bbd052e084c24d88531841126e0048199002e0fd224cc255184d0fd60ca8a8286c3065454642618e823102110c3df04e104662ab8d1d0232029a066c741151d00260668069001103360048eeb001206641fa8005001a06541b08549154e298c20c80b989ae0332002c36d07da3ffc05c82210d86001413043f59b32002214fc29f0bd219e21cec2c325fa388a004c199032a00241ef932106d20bfc16186f71c450bfe11483df057e42fa12ec3df26420da487080330a26125c999400980120bfc1b6927900660df41fd820784260a5c98281e38d6e02e2004c0091552152c29b81e3020e2a8c5488855115e20941ce820704ba2a7a103c1071522215445587690da2081a1cec5371552152c553830789ae1572103c5571542137465e8b13024a10ec24480a700d60c1a0f1c5370a960db45318a5d0426007c1d9932b154e2a7c26c820715222a8c42a86d1115222ac862876903c61c7435b8607060e019408f9373271e0c22183caa306da0e2c1c08aa1197a04949d28307022e01da103c3d705964cf410387a5016e1b1c0e5872d219e099a004d27900660e7408e8ce30a26436c99f92791cbe003401983f500120d6c2ae4009a4f20db4019800d023a338c28990db07ea02e472f800926250fd642188452182431442a83f51885007e308801e87cb0f94165835f22dd0a6e01282c710aa2af2107c041237901a67ff83ed06da01a403280891c460614360820e84ef0a6c090c34f08c90026035855d27460db42618ee7235e477c92d8277001203f46a240b98aca048405c41a994da2154530406987da01a40c2811f0351125e37b927921624c4a048c15d0e160fb405a87a71ffe) (ReplayFast.packedGroup 6 0xfc0c78057006a0b341a9403f8e9a00fc0c78057006a2c0c1b6873d0126391c7dc838b0dce1592011c4d90045024e01f80571475008e3208fb90cc6395436b802280af024c02b873d013e063c0cf8346813f07b4049c18f00ae00d439e826106b2019605a86530011015e965803500ae024c004873d00ca4a6c01a8057012600240c781950675024e1db873d261d019e965827c80cb0da41db811d2642451424e815307164e6a02bd29b006a1cf40c7805700120ae49634057806a0cb201fc0350e7a3a740044035807e00d41bb8035007e1cf41b780570c5a063c1a34057806a00fc0ca83f4806b00d401f818f06a6060c01a803f031e0d4c06d80670033019408a818b00ae006404f4065862201941c583c102da0ce40b840578aae046c08a818b00ae024a017c21307560b5c15e802f039a0d340d784751b56475c6e94067807e036c01a806707f60a5c109818f06a60c4c35e9305002e073a01ac2d701b60eec39e92cb1dbe09ec1b79145031e00d401f838f063a0e4421781cd069a3f1c0d7840081b700fc06d819507f9036e01f92cb01b61d040ca8a6c81b70eac39e803f25920dbc15c818f032a036c19b833b07be49041c1848103420cc40e6834d1bb20a4a0e7c37d0e8e1d3463741a9839a0d347aa41599992044c6d240db8e8229fa01fc1a902b21c2c16b873d0ab6063c0ca834106aa15643d380b507da44747ff8017007e4f1420f862905f6185406d82a5039d036e26d9060807f05741e091e50622036c01f41a986c205640d443618482056412a8118864f135c2668b3c82b34a6c0ac4317856e22620fdc4d900c105660fd873d22321cf47dc866309b21b5c0ac82bd064d07ee39e8e6f03f61dd451d42f5869a08f20fdd34f03f61d3406e41fb8e7a44646c4834d0592156c16b873d05ea07341b083790aaa3ee418b90110dde07ec5aa43799b12073414882bd06220c7480f86990d3e3ee48ac9021113610d436386e70076407469885b708aa1f7c0d687b904190d8639e86f31f710d6e1648213035e0d3498b428387560a0a130c74904c10d663a48b0c85270a4c0d78213079e0b241a692d30e224c5a17dc74d05f50d563a6841886771d0452343378e82296a198c74115350cb63a08b0e864f008c35486ab0c761082183c6bd23010bfe213889a85f71d245e942f789c200ea126c1cd04990bce0e6822585920d3411242df8c1e0d2c97541a585920692126c6d10499076e1af81da85ab1cfc196429b8bf20d62112c3d1044907761d682f283231cfc216417d8a7a4c0208cc2c522f904261d1829a82070f3c1b040b39d420462048c2ff17d9022e08482d4803f0244059801f031e2b8a00fc18f0166040c048807b15b6007c1b7875502fa0eec01a914515b22b7476f8ac7039a0d348148d6503ba17dc045417d81221282081c0b301222ba426b801f020601ec56d824105be2baa081c091094202ce0c7801f02060eec1b780b3012201ec583817d0eaa451476f8ad103222c520bec0b301222d1426b82ab07e62b442f48b2e820702cc048818f08b502ce00f809100f605f4120810304d20f6c05982f711360904299818f09a62c3c580854b0aba00341fc8842820701ec048817d003e0904059810305ef0bdc44d4103831e040a0bec00d0a92024403d889b02fa0bde269819a858b063c522417d831e065451c410396122c340be8b04803f06640488103003e02440cc82c485cb063c59142c585ca15242a68b248507084c141401f8332007c048837480bf0eac0d7805e85370f1c3bd401f8122007c0cc8103831e2b7a00fc18f0122066403d829b003e2c0c2a284d9257e117c19b84d91b1206bc03084d31135017e1a693ec805b4afc2fa85c5022a005200fc18f03320a6c2a2815b01222ca415584d70a6e03c4317802d15e2007c17d8415012a15541aa85f502e6040c1c086af0e7500b60488199165200b444f87c109ae0aac29b80f10c5e184403d8b0305360bdc95f85450bea05cc08a8381070a017c162828a85ef02542058d888537024451d428385264cc2012cb0d161e009417f425787ce1b7491a424386ce41341f18133002908fe2668ab084730aac01841a5869a341207ec3a301f902460488239002e08fc0c181a504ae090c99581991799090e0cc8c66847f060c00480910472005c0d2800d0a9236640cc835b033508e60c180910676003411c823f0306090c12b800925e20a0c5e68bc707520a8407e428383324cac633425783322fda121cbe1192e4cac60742398122090c11f8183001a4bc400481990472135c26689fd112e430442a849b04f6086211cc2df0011042e86d813706ce08e4289811b278605ba03cd2bf021604c412b807882170fa41418489022a036c28e810a8487066411f8091001a15240c180090336135c2668c9f04f631ba11fc017012108e686d8137064d07fe121885483930d8c0e4834282032aa442a8a908173137405c40fd86961192048c537032a024205cc11100fd024607e80911566129c2a48a6701724a6c55b409181fa040494d807b07861d3c0484101820206a60c1823e8203003426e85492422049403d82f703fe225c44e86bd033620c441684e70202111454e40fd81fa2ae42538a6715660f7c2a5807b150e155c0c192f1091229dc549812510aa1b4445488ab045a1da420940fd8472))))) (q (q (q (ReplayFast.packedGroup 6 0x150416f405380120ebc00f8163018a05a439e92f100a603242a78855115243144fe801700f5032600481690e7a00645f4932b002e3272029c00918c20b1c0298c54818b002400b824118d6009439e932b00322f42057c00902d21cf4628932b00322f22031c019003d008e00b8c6a803f00240318afb003e0a8405783ef16861af4062874316a203245738213260a008c59d40c98012018c00f80af018a1d0c5a8873d168614f435e8afb0f262cec7378b190012137406487db16661ddc9fe40c980123ee456a86c705e9031e00484e7084e2cca062c00916862bec1508e1300ca06f2057c01f00c600247098b4315f62d3c35e853d05421d2c0e0806586a22b52031c18d003d00d60ab83af05920dfc31b401f801200d41d782d700c60eec9658755259209a4120836f228a0a441e28edf003e019457d8b4315ce2c6456a84770d7a0d346d8835a80cb002403286bd181a315405e80c480cb002405780bd00ca031462a40af80122fc45dc8b6b02560b24368834d00ff017c596832280cb002429e84dd02ae153c1d780bd018a2f245c5803f042611f4982860718a2151488891db012a04341d287bb0f7e1fcc416845d09de10949fd403f801200fa031c009006a2c9c5fd81570aa202f41ea806518fe01fc5e8829704260314622836700c631cc26e86bd260a31ac2a285f502e604341c18381018e14f435e877703f2086c0da84ee80c7002401a8b2700fe02bc63980090a8a02545fd80bd00ca31fc03f8bd1052e0314622836704260f542a883af09ba1af429e935f0c0e018c08a813b0272032445487c72382099c31781cb09b20d0c0df8e54819300243de88b1045d018e10983d502ae05c41c1838100c6031e3cb87c726de05ea031c53d0d7a1ddc03184ea815f00245fd8bd104260a5c6359305011b1af4639407f80122fec6b98009078231cc29e84dd0f2631ac05e855102ae01fc0b6810d018e1df405783070a7a1af42378471011a0b8a057c009015e31aa063c53d0d7a1ddc862821b09de11b417140c587aa055c1d7812b05921b4431b92f90f2e1e6c3cc87610f961f7413180c680ff002404a879318d631cc03f877d015f002463184c901f2020c5c740978012054c040918901f101fe29e86bd0eee431410d82e308da139a032c0090e9e2fec05e806526723112032c00905e62e3a031c213075e1ef40d84035801205a439e8035164e2bec5a7824116862d44029c9fd0a9e10e201ac00902d21cf41d7803517f609046068c1513fa225c860885517e202b402982be801718441d7809709ba018c9aa837b0016049c08780fe80a700240568291182605a439e879318122dac69285e9180500d600483d5017a15440ab81690e7a0ebc029806504820dbc01a89fd112e1e54860863700fe31841998c5e80ff0f6c056829100fd00d60048035194901fe00483d502ae225c451879521821f140bd812504ea1fd41098be706662fa2032c00902d21cf41d78c7d046e31cc0e98bd113fa084c308846105b1014e00480bd0aa205a439e83af00a609043c9807b13fa225c3ca863700ca318462f828d18a101ee0048ca3194a0a3464a406580120f5405e855102d21cf426e89fd112e1e540bd812500ca043403f406586de3c140a986eb0f0e0d0a029c009017a05a439e83af18fa08dc63982a313fa225c3ca8637188a1e4c63584cf22be18bc12b403f88e62f2201ac00902d21cf4651823917bd00960048168803f00245a88c1508f62ec463080bd044900260cc8195019200940328183019200d400f802525960194004803f00a629dc01f807b00ca002400680af14b20b1c13f86d111561f7417a40af806a14dc006812f007d014e0328035001a046c4fe84d7112e4bc486080f6807f019400482d7001a00fc029811b157101ee978806480a700d400f803f098608fc06286210576014c1614065806a007c05f8035015e00fc0c78a47003e003429b812f25960b12012c065019201ec01a801f0f2603240c7802525960c9a012c18f006a007c3c9800d0a6e00fc0128b3f15ea04bc9658b3c804b063c01a801f007e00945a38af705fa4b2c5a24025806a007c96580350a6e007c00685490aba210c860811b031e00fc012810701b62d4c07bc27f058d036e0c780350a6e00342a4855d1086430401f811b004a4c4c04a8845103e183c757889a819303243c080c9006a37840048a73007e2aa4006855721b62a4408086d111561f7417a8a4e8193019401a801f001a1e4c0c783c10a9214dc01f8b2105ca133426e811b0aba2c0c4218845023a43043bb80c9044e1adc17f84e6818b00fc0ea40378782056c0628645056e085c1f182e9062e075c07b8037049d01ee01a80bf003d00fe01f803501b61d3c03d8093a1de0e2c7dc836d0cc61b5c73980c0807f024c06d803f0332378401a807b2626025400685490f2614dc19a82e506ea183c265855d108a207c221889a81b7036c049c0930599036e049803f0332063c581409381b636640cc81950125046e2a480350335024e01a803f01262a9c26b800d0a92066c55040db812600fc51d4023867e1d3c69e8022813f0aa41588ae88127066400680650a9200fc01a801f0f260dd417782e480cb00d400c801e807f4b6c01f405787c21d4496b403f803e00d602b803f06ee00fc0c78057006a1cf40328340807f) (ReplayFast.packedGroup 6 0x904085801f001600b488892bf01421bac121402d80121cf40d793651bd618a464a81af0d7a1bdc803400b80120ebc1dd91450e7a02b415c829106c60f7456a8ba9175e2ec44a285510a7a27f430883d9112e227c054879521821f0431986310e5a1b1c364904d02660cf45d1800b025202ec16d401f80120ebc1dd91450e7a02b415c829106c603541ee8be715ce2fa45af8bdf0aa20f644fe889721821cb4363904d02660cf45ee8d250bd22f5a00bc009000a005c00f873d0e86063488c8458803f002400f8017000a00dc01d807903c236cc02e8b1915ce0d2c154802c80bb063400b403b8076063469e818300122c645738b3b08662d4201dc009075e01440e3818d16a22c6459d854127ea02ba01bc009000a00dc03c8db30076063404f8b19069600b201dc793006f00140c18009075e36cc0c68b4f16322cec158807a806718dc9e4831e803f002400b80050216007c39e874302d21d8c0c68b50803f0024002810b002e00bc3b183cb003e07840c6858115aa0d44016c1bd1685007e00480050216005c0178037031a2b9c59d80650552185404e81eb2611005e004808d001200b4002801f17a2005c0198c6b00f22c9c0048c4507a204ac1648bd11a7a31fc36883f100fe2e3a019c009011a00246228893113a1f5402f8b8e805b00240468009005a00ec44f87c1113a20b400f8bd1002e00cc6358b8f054a136402e8425001231cc26e853d09cd017622f85451fd2459c303814880771cf4004801f17a2001400b803318d6191400484d90a8a31cc17186070b464c1c35180a50bf248c2016c009000a007c5e88017006631ac0858b270ec631fc2a7803b112e0d9c1f183d921821cb43638133209a04ec016403b801200ea019c0090c2a00cc44f82e318e500ce004809d0c2a1f042018b8e802f002400f83af000a08dc63e802504aa00bc62282c9002e01e45938033112e00ee4fe8c7280670f440ab83eb0f2a1fac31b8211016e194c2aa82350515005e0048bd118fa0aac12a823718d618a404e8d11099e3494186889f0bca10943e087e9043e005c371823b007500be00482371a72001200fc009000a0f040288b27003e071c0f08c7f18d615040178c450c8a0234004812b0da20b241ec82b7075e02bc39e8033277e0fc430383230fc64f82019c12b05921a9430393e1112e1e543ec863705120ca2017c005006e007e004800500a22c9c1d7823718fa34e491f8009188a09541f582171a22225c44f8795104618dc05b80d305a6194c2aa845d24d5006643a81c30226479c8e586b509323dcc7678f5b00ba3dfa00bc09d0c2608ca002c009003e005c048927921c23024289853100322bec86d825d006600145f88bfb177230543688d8d075218542a7874305021cb200cc009181a13742a8818d17f609040338c1518260954047840f17e1005e004801f00c6005c120836f005e18b412e827b0e7a306c61b8c3f187a006429e8855178601ae45483b30c2238fa017c0090482058c017927926260254033806b0126064431a8b3b087a3142049c00902d21cf45a782c7017a10da035c00925e62d446308cad193a02f431b87970f36207c862877f0f961dac04b402f8012306c5858c3f017a18dc97c879b0c6a1f2c61e92cb1786040c5bd401780c601ac00b836d24f200cc8708531000a024c0f183a9054203243a1802f015f474c38d4093801249e4635820717a1005e004806b003e309400b8c3f0e8600640578bc2802f00241f68017003230cc5e1816b265501ae004806300d6024c1d4818d16a22c643a1827715a9024e00480dd164e31fc639812b0aa202f436884dd0c6e10fc3cc406b803e018c06d836d023a4c4c93c80930012007c03180db262602541df811d02e214c493c80c707920a840c68b3b00d600241d48169169e1cf4307846325d5031e00480dd164e31ac1e780bd0c6e1e5c3cd881f218a1dfc3e5876b012e01ac63e409784aa0a8c267860f1a2203e4241867b06e601741334093893a473a035c74f0125018e00f806b077609048a292f10eaa018c047c10708d1018e0048b0b187e30dc61e853d03220b54031406ba5e2002400f80db077e047411386b7011e49e4870853100d606341d48b4316762d4426e87430e36227441680c680d7002400f80db077e047411386b7011e438429885170a264c4c04a9279046e0d9c5938c7f18d631cc05e806b0b36130c44d842726c61df43cb82db024a35cc04b408f877e04741b382cb24b2056c79e931324f2023a06dc009210902be99580171865018ea088bc280a700246394023801241c200fc0090046014c5fd80af17e2007c60a874310aa22a486289fd1819007e004802300a62fec0578d8d05ae50141d7801f00322ee415480171812150430a92eb0e7a094a029c0090046007c1ef8c0d048230540578bf122521cf40ff40238012008c1508053015e018c6528c550e8603f2031c063015e014c011801f0d7a005c15080c90e8603f401740c9801232749a88be880a7014c6cc801e805f0024628932b1791008e0048053003e09ec6cc8c7f07ae008c0578c4500322f4414b802e815f4bc400f4023801200645e8932b0045014e004801f00a60fbc11b8009002e385c9088fff024a02dc0b482a1015e1cf484781090ff21f643ff86c71a9e18bc0628287194503160048c9480f7)) (q (ReplayFast.packedGroup 6 0x9c1db8003035a0ae415a8291004a1cf40c180151b5a012c3ae856f0b66031408c824f026a02ac06c821d0216221c3088acd03e50316012873d035a0f74062813d02d6047423492790726086c85893a302d2221c267828f0c5e19dc43c90c12632194c04740c5812a009439e936524f20ecc10d80c5046614f4981401583060ae401382b5002a4c4c012873d0f0a06b4148811901b2042c308936501f604040db839b09863e6407e853d019a03c200ac2b9004a1cf41db82b5000606b41ee8291016e09cc00a8265028205b408c80d9021606fc0fc8611076603f429e871d112e1e5431b800c81b302140c3861102d5032e0c18118818f042c0c3818302d501c60de81870201009e0c183dd076e103439e8865189205b415a9311001e004c7e585af0c0e000c0d682b90522065c0138071010a037406b8141252102160c3816b01324c346974055a3ae2bcc8f3811303e5006602a8018809345141b1838308d500660248025253601240428019228a0d941c1846b00b900660ff809102520d3406380930da2009415d8203035e032404c801906de3fbc06586e71fd9032e35e81ce810b067c02e4049880e012410180230192021402e83e5018e07fc074873d0ea247bc049408580460244064873d025201740e7811125e203640ff40558002031a024c2232539009e2b78578802b0dbc1ee83870812171c44480e7002a136c065804904a6056c28d80d7048e181c0138acd21290126065852d02be0e1c0ad851b072a05840ae80850606402489984a30882093a00ac0cb02b6012413c82b5057200540138acd22e6094c10d80d6809306240778054802b032c00a8189056a0ae40ec8253048e259c042939106ad00560b0815f002a012c024805504960762129c15b02ba093e08d818701b9092e218815280ab0e641c380550c0e46fa123cb1723ce259a121c39700060c0a120c7510049010e15182970279010602180411e0903e607c80d502520b4406d414383e213740c586bd09d5047e39e8024822f043c0c980dc80ef045c08f811d259637840a18076847f37843ba809e847702ec0e681de83730b3c1b681b8847304243a1810682570454095811a8013002423f4237801211ea11ac00908ed089e0048236844b00241f8421f80120bb210dc0091bd508660048d72842f0024959420780124bca101c009177108060048afa83ff00245f841f980122a5a0f5c0091835078e0048c5083c3002462641df801231120ebc00918c107560048b4283a7002462a41cf801230320e3c0091915070e0048aba8383002465341bf8012290a0dec009167506d60048b1883630024585419b801231aa0ccc00918c506560048c7c832300245e1418f801230ca0c6c009186d062e0048c2482ff002461e417d801230fa0bcc009179105ae0048ae682d300245ee414980122f4209ec00917cd04ee0048bde826700245d5412f80122dea094c00916d5049e0048b5e8237002456a411580122e2a087c009171d042e0048a6a82130024552410780122b0a082c009155504060048aae81ff002454540fd80122ad207cc009176103de0048ba881bb002452b40db80122e8a06ac009175d033e0048b9a8193002453d40c78012304205fc009182502ee0048bfa815b002464d40a980122b02052c009194502860048c5e813f002463f4097801232b2049c0091829023e0048be8811b0024648407f801230ba03dc009180501e60048bd6803b1c34387801c80eb00245fd819314f501be0048a9703263112035c0090641019e37b8143061101960048dd480c70024561819318fd017e0048b51030e2b0a02ec009235900ce09587950fb200ca02cc00917921b445f14051801236fa01dc009090d00be004938917a1008e000800c804300247054001800a000400b83dd21c2053c1b493210a26007c24b90ca803f00140008017029e04f200bc0050306005c000931324f200849d1836d000a05fc08e8104802f0024000836d000a05fc08e815b1cb6014498990e123c2144c28b8519002e362400f83a9031a0ab458c846316a21d0c232401f801200040ad800506da047472d931323c2438428985170a32005c11b805102fe2c9c02980dd18fe4fe409586450da2007c42a873d056e0db408e8e5b077e033c181856504961b041b886a4803f13742a888ab115e1da43ce84ff02f610ec02c4017842e0fac03a8e3300de454412382f680171af405740018012001400580010656309400580050306008a000c0090016001461e81690e7a060c0008c1b0046309405f8241186e2f0c61f853d00d62152000c009001600140b4873d03062c2c61e815b061e0f8c1b3802f04e20eec05f8241052230dc5bd8bc3187e14f430883b30e3a225c44f90c10efe1f0441188690d8e413409981df067a30cc314809d26aa133c69284430002080410190231c8203e418a81791f81002e002801707ba09a4004800b000a005c1dd83dd003e3b7c1b78241225209c439e8291006e00ec2a2911123b60254086802d00ba0d34175817d0c22328a02ec00918aa08644fe8611083900b600483af17162ea40168bb08077002414886291bd600ec0d7936503ea0d34628403b80122e2c5d88433174500de00483af17922f7c5f4802d8d7a14f4057401f800a02fc00b400b800a005c1dd80d5015a451476f82910572) (q (ReplayFast.packedGroup 6 0x446c456876b003a19e426a889a803b420c00f40078046032c003800f05864b2c00f802b029e008c003800f05860174127801d02520a74065873d001a226c26a85e90115007600380cb02721bac01440078046053c065873d0772001c00e926907ca000c15d801f001a446c015401d819600741ef83690aae0b0c24481bb00cd007601180cb003a00ae3a8805e803b008c09480cb0e7a03bc003c023029e032c39e88ad0f961dac3aa81ed003e001c01583df049e017414e801c805722a486288ad0f961dac00390bf00060a440658755003e008c0f683690e7a00747fe802b0c6a0e74083402b8196008c0f68003040e0a443aa801f029e1cf4135826d046e084416880d503f200ac0f140d58196008c0a7873d039a037407c802b9a5e181c110401d849e04a402f81cd0c6a00aa003c0cb0eaa007c01181ed115a1dac3e5814f06d21cf41dc83db24d20f941488003049e017c31a801d000e072c015c26b01c202f414f8500803b0b2c73986df0db21b8c015801d033a388c69040cba5960092061d20b000502fe1eb84790e6102e6001841080ab3db47a78fb500aa1c447b540af9fba1c447f040a983f2073406440a781ba0a7406440a5814a062c1d380fe814b0e8c1d681088143021410f803b014206fc0fc828301fd02861098187076206d40d8809d845e025e94487ba805f00bc08b806f00ea0af40e68f5324c64cbc58f8f5d1ece13dc7a5408981fa064c02940518336064c080402f80a200ba032c0d9013a05a2022c023021500f6011809c803f007c1b7803c803f007c01287510079007e0e08001008a019400180970382000402280bf003e0284012873d10aa22a43c680a91a5622240bf813d01321fec0524045812e07040008119003e0284012873d10aa22a40548155044e022400f80a127ca4b541dc80448113009439e81c1000202a42a183b5003e028404b88551152431438d86b7044e22ac3ee86d1080a022409e80d505ea05fc71182c3023102263c6815507a6084c04c822d0ec2059c673817e80db43143de83b30e3e3f64118404582fe08b409e401fa5e2046400f800c807b008c03240178046144c00b81df0033436c6f04017802e00f439e8de1008a042429885130a8e014c6cc823f030607c407386d1017613740368019015e0dec08782190112073409280a70c5e11e4a0540a7a5ea029c05b843b01ea10a427f40af830636640738045030602ec0f886d10a26043c0e68089024a4bec194862f0fc2029c41a8dc28113144c8cd848901120e2c1c080ca8033062c088814310520064087406d86920db40c5810f05920924596823c808b36640f8854f013d00f60118de10a26436c0ef81f10212005c2a38053008a02540b280ed0132052405c86210316043c01e80bb039a136403b80b31f5501160f884dd0a26436c0ef83b50a62145426c8d99013e153c42a86d1015e22a445586bd0f1a1da40c5816706da043407484f909fa10ec0928ff916ca054c061804500f9005e113819503e204d40c580170a8a3784034c06d00d2052200bc1f1002e151a09ac11f0046042405cc0b900a503ee0c8861102fd03c60118de0813b027404c8100815b132426a80ac81cf039c05d83d7013d039e1e683c90125036604d809d0215035e308873f02ea1c72065c2f902a5031e1d68155042602643f5878b0ff5031604e8615063607f2045c8550c6a2292036c08b00da003400081090132385c0ef8fff016e0aac109810f0206438c3e3408b830602ea036c657044d013e2a98332804f009c122804f0409009e122802708a6111479340279e3e113484940198fb20bd2001c019018a000c01182b5002a0ae4012802701960212013c10b0322009439e8179069a0b2497f813a8007006415a80c5002a0ae4001802501ce031a00ac0150006009c03680d90046022c07f8187030606c2045c61101ae0ae401284050e7a0f7414881af26ca03c406980ed013201840fc8101069a0acc0fa8f8b0916124c139839f01163e0a078c611004a1cf420587c1113e03ea06cc02300da009c15c802500060ad4065803b05720094065873d056a0a4406c80ff01961bdc380889b01fa17a435e900281970f7499e81370dd60722036c2b90046032a013c2b9004a1cf400a8003056a01b41d98027043649e405481190132076c00680a101d21d4404b40e98a86215405788a90d6e1e341808308804f0ae4012873d002a000c06b802701421d440738097015203c4697406d802a000c074806c825306d40c381f8823b03f40c381d480db184415c80250ea2035c013806d0e7a03ec0c180f100bd03ee1d9871d21da14f407e40f1912e4304077c855001903a615c80250006039e37b8208819b05fc142818c818b00640c181330002093a055c0ff030e06c2042c16b030e042a01dc03b030e042c0d780fe80db07e40c381830369012e01180dc804f0f741db82cb00da0c1200ac2b90029000e15c8003002b101c012400385720ad400191cb23ce48040898025080a3b7c00a8027010a04f4054817f0132012c08880a4810b3ed401380250e7a044c90091e7035a184408581910276077435e8e270222082c7d9404b9e923d1c1058ec4804f03543088126802b0ae401282b50006101439e8edf0226479c57981ad052200540f980dd0306021200acaf30226472c13c80fa8007) (ReplayFast.packedGroup 6 0x5e402f834d0fb61f4c124813a800b000c00882130009004606d929b05720aec02a800f05ae00d4978803f06c6009c0018291007606fc05e801109b2018407680f31da246d4763403b842e02142a18099052a3d3c8da8f8b01c207ea01ac00f05ae015415d803501b600ec01fc4d9058100ee15d8003001e009c00482d705720a443aa836f00760214041803f00820264033403f9dc20734094403ba26a048c32740358012009c00782d705760ae401181a1006a055405481591b4a03948e58d02806b002400783af00060aec01a817900b20f3c1648ae105e900d60118009004e003c1d7800305720a4401a80a903f20f3c164834d25124fdc3da87bb0f8e08341d280d1020500d600783af00060a440138099045e1eec94487c30eda1fec0e94009804e003c1d7800305760a44093821300124bc4025811502aa026404e400980060aec0938213004e003c1d782d70522046c0ab83d50eaa093c1dd914501ee002435e87eb0f761f4411782f1012a02640868f0501b9009e15d800f00920b5c01383db04d200ea013c0030576003c0248235017a009c0938213007e00d4099404980060aec0138127001e0b5c978804b007e00241e780c701ed009e007800305760ae40d7802706de4bc40d0803f0092013402cc6c700b20d74047404d839a0d3481286e7204d012615d86bd0275009e00781af000b000c15d80050109003e06d82bb01aa000c02a82b90522009c07f812f032202ac04c83df001a136403680e1253605f400781eb026e012434b804c801f153c10981cd0da203d405f87c70f9618bc3de88ad058615841708855001e181c39e81b280db015401380ab0576064426c80ff01320aec16083df025e000c059855725e2432c0f581cd1eae083c1b781e8804f015426c800300e20f7c12783db0252073415d808507160da41db80d500aa0ae4148806d01a601843c280e7004e40bc80f820b1dea05349cd40d3842603b4070822f264e03d2036c003057601c41ef80850426093c1ed812907fe0e341c58369076e015414881ad0fca1adc03f80d90836181c9af806d01a60c9206cc6c1053501c63aa932080ab0ae415d80db016201c406c8055000603bc3aa80e9019e0f7c2a0861503fa1eec3e188310fee121424185090a1a03e47bc869312b23ddc01680a301d63b2a07cc6990d3e3df42ab80a3091204b400640ef84520152074c12703220dbc02481a1035205e202ac0032536085c14882bb00e2036c074824f043e036405882b9010a015c10980ab07560e943dd92890fd604a41b1932b26a21cf416e805481d30aec06d80570075036e002800280e3000c15d805702d2036c0c78213035e0eac002806502020e940aa87bb2512078c9788070800b001400640e78d2636b424f40279a3a49d46b2802681ab0ed41d9810a805b11540164083810600b2067c4c90059032e228802c818b113c01640b9889600b2056c4490059028e223802c81431114016409788ae00b201ac3d10069023694d8240803b00746f0400584b20012045c389048502061d981f680ff14f42a180fc80eb1d4403f403b8076093a02bc02306da0204016808b00ae37840288089018a01d202bd2d500e2023402b408b8b62020403280b1011600b402880890992109c30a8f6f01463dc2045c081011600b4001822900e20236062811c811700b403280b10c52086c26d80ad1ef1020601680650162042c04281690102064c264814906d20edc96a92410b623dbc35084da810305a4213813a80ff195c012407b85560abc0934027804e00b203ac18300e901e6213802c807b0254888803c80af000c695805c8023001c0018259057e1d5406e8007021603fc0d783ab0006084c12c8113052201041ed914506c60e0c235821f037e0f54008806101da0e943dd87950f8a1fac13a8125085605ea008c011037d010606e80ff035e0eac08982590102359405481f902b20a4c7e840118006096400382bf00ae044c0bb801100822b34127803b1e7e136403240678142093a020c00304b205dc0088007057e1a341dd8041010e01cc0338f9102e5019e0038041010e0eec9d18495029a05c202fc179024e0bd40c840578006096400382bf0d420edc1b4825902ee00441ea8157000e061c20b840d1aca0e2c9cf939b003a093c094813f0426040c1d980a90f8e3e3c0a58f86805b00b444d8057004a0f7c990807f0046041402f83b102aa02641b7832f248202e40678383042606bc23583a5012e078202bc7550046041402b81e10e7a007c02f81c721da225c86088550ea2023202fc00700f1015e003807906c61cf40118105038e1d543a8801f011a43b43088897113e43043e0911b00f6000c695807f0132100c067402d8332064c011810480574a6c00f401d810a001e0658751003a001c097802b01961cf4016800c8057007401192f1049d00a60c18090803b032c00e800d07be001c39e802925e207ac0c185570122122486581cd024a02dc3a8817d0a9e21543689015115a0dec0f34029803a0f7c2ab8489024a060c97880cb001a1cf41dc875500ae4f9400f8291000600ac1a681e103ae17a4014402b805617a40f0824d011900ae103802903ae08dc04682c9063e020c0f787de805318d40d2911b22d6078200ec0cb0eaa007c011836f111201741dc805700be18d4157873d001a)))) (q (q (ReplayFast.packedGroup 5 0x1d5400f8045037e013c45490c1001203fc01f90be801300240fc803301920f3c12f8052808b00541a484110eaa007c39e8107001207e401980c9079e0f7c20490bf07420ee407f82a3021602042838044802b00540df8033001203740d080a701520dbc8084015809a03fc0bb80330192001c96480150215013602681070066032497b836b003e047c02790c1007f001c1c0838b0216035401f404d82ee00cc0648007217e042c07f92c9002900ce019805f020d00ce02a800903f2016407f82c90306087c02688a3037e0f443fa8211112e096400183dd0ea210440e183490065017e02a800903f2013444b90c104b2000c964811f10aa070a02cc2590006038a02ac3af01aa053c07f404d809a014e003810a809b0cbc00f811f0c2201fc38e40158426007c14c8611037e0f5400a403f8c221eec44b81ab1fb21c6200ac11f043e1184454931b011a041a004c03f000e042c06e8009002a0afa004c03f003e001c08580dd054e0d8c1ed90bf01fe06bc00486bd01f9012e002800304b2001c15f403f800a051201ec16b055600fc0e88099007a06fa024c003007f05ac16b811b239600fa022c29901ad002600491e702263ed45988f0b041641a2021c0990083084c14c830a807f0a9c0d78008806b01bc1d48743024100b601a8021000e00b201ac1a7004100b603d801e804f49e402b402181e2060c0168027000e0082016c2912592060c10c40218042007c15180ba804f007c02182ab0405004604f86d103bd003e3fd878f049100260048fdb00223f5400780610172025c7eb928b1dc5003e0088fd5001e123c24882511e9a12340048fdb005a3f5c0628ee302a205348ff8fd31f4a05bc7f08309004e0b9c07f402d801e00447ea84911e9a00b40728ee2805b00449458fd4802300247ed802d1dc6028c7eb80cb00c243a42549075029a3e940a88fd3028e3edc8fc803e801f00247ed80351faa003c0658060801f00247ed800f1dc600d47ea80a31fae43a42549075002205447e98fb700e605347d291470bc200fe7e28bc1068612ac8cd812b068900d600781c51dc5003e004800f1fb500460048fdb028e3b8c007c0c5005a3f5c0d18fd4801300240088ee3006a47747ea800f0e0e3f4c34d8fe508220fdc01dc19b00f2014a01ac00f09b20022007c0111dc6003c7eb806101421f9c7ea40279fa63e947f0830905ce02640c8401181e601840078fd7015a3f5475980e51e99003e4408fb70ba61c0438386ef0df63f947e98fe3023e0c640078fdf0cfa02ba007c11f0e463ee40eb86d30685002608f9000800b0aec001800f05ae0024008837b04260014978804500b2) (ReplayFast.packedGroup 4 0x66c2d681488003008c00481930026052404c8057002e00b4000806301e2057408b801b001a153c0088031017608ec15e802f0426155c059845f09b2406405f8dd70a5e18bc357825b248d006e02d82cb06be4cf41f287a5042a429c01c86ef0dd61a92009c0f1002600c41f2401381e20db4018802b00ee004c00d8131010e054a018c18301e100ae011800901e2064c08b836d077a005c0ae855700ee022c0dc81850c9e030421185f70a5e119c22f807d00a206ec04d81811dd24f8c023803b019e08ac7b74001801a366494d80011bc1007600280c2802b064c004c009021237840c180c9002a03fc052801d1c2e48447ff81f9024a02dc01580df01b900ae7ff80b71c2e07e40c180c90012008439e80b50f4e18bc36380dd05ea02a4137401d80120074004802101ba0c3c0838009021200d40e14015801204246f08183004203741f283a903f20d3c015810704720052015c0091bc2060c1f281f902120ea406e80c924223ffc1f68125016e037c39e8e47023d00760fc80198aae006200ac465038500260048005004a1d440048005023e007c14880330192041c00a80070216084c2ab81c32666153c05b81e4802b0024002811f003e0a4401980c9037e00742a980bd00610026004802b00ea002600a834908221cf408380330192)) (q (ReplayFast.packedGroup 3 0xc08f801f25e2010c01b40158096004e0098015006202ea00ac0f1044e0964978884b0026077c010800305ae00940878225281e073438290108007004c012801f002a000c07880690ead000e00a8007004e00240c38003023e007c021816b003a4b52001c36900064b546958200802b004c08f801f0316001c0c88015001202ac0218028802b004c0c5800701f6064408f804b019a227c3e0801501220f741b78270802b001c0c883b326560b84008818e8027008c00a4011812a02648888008801f080497881fe8003000401180f10112003c0118018801f008c004819300d601bc11282c9002e003c04a809b0132) (q (ReplayFast.packedGroup 2 0x101400b800b030e004c003802d00060b5c00f816b007a0754008933700921af47b2400b875a02340bb8183001e003404981cf0a86002a00bc0090026001c08f801f0032006c00b800c8037001c00d40158026008c004836f000e047c00f801527ca10241ee805d0032006e0b58011008100660c38008802f) (ReplayFast.packedGroup 1 0x18001000a4b22000c0010007000c00380230011001e0098007043618a4016816300ca02c400e8f628007000c009802300120094046811f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34649 : (runProg 6 (evenMask 217) (s34649,get4 s34649 0) p34649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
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
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7545,(R u1 Z3 1)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1643,(R (R Z5544 u100 100) u106 106),Z1643,Z1643⟩,⟨(R u113 Z2708 113),Z6448,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,Z3842,Z7706,Z141⟩,⟨Z1190,Z5115,Z1190,Z1190⟩,⟨Z1946,Z5749,Z1946,Z1946⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5235,Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z6048,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6820,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4378,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5352 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z6226,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3401,Z7027,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,Z7582,(R u65 Z28 65)⟩,⟨Z1091,(R Z4693 u112 112),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5599,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,Z6484,Z2776,Z2776⟩⟩,⟨⟨Z282,Z3878,Z7775,Z282⟩,⟨(R u8 Z1209 8),(R Z5141 u106 106),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1974,(R (R (R Z5838 u106 106) u107 107) u112 112),Z1974,Z1974⟩,⟨Z2886,Z6658,Z2886,Z2886⟩⟩,⟨⟨Z502,Z4240,Z502,Z502⟩,⟨Z1382,Z5259,Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z6843,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4448 u107 107),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R (R Z5383 u84 84) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z6288,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7151,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7629,(R u65 Z62 65)⟩,⟨Z1133,(R Z5067 u107 107),Z1133,Z1133⟩,⟨(R Z1791 u39 39),Z5649,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2821 103),Z6516,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z340,Z4130,Z340,Z340⟩,⟨(R Z1251 u72 72),(R Z5183 u112 112),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2029 103),Z5964,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2976 124),Z6708,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4277 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1409,(R (R Z5292 u106 106) u107 107),Z1409,Z1409⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6126,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 Z3267 62),Z6889,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z930 u84 84),Z4510,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5436 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2579 49),Z6380,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,Z7348,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,Z7662,(R u1 Z99 1)⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R Z5701 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2845,Z6552,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4168 u107 107),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1316,(R Z5212 u100 100),Z1316,Z1316⟩,⟨(R (R Z2133 u106 106) u107 107),Z6000,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R Z3051 u107 107),Z6793,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4327,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1443 124),(R Z5327 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2491 49),Z6180,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩,⟨⟨(R Z986 u84 84),Z4550,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1583 93),(R Z5493 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,Z7509,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7559,(R u1 Z13 1)⟩,⟨Z1008,(R (R Z4655 u106 106) u112 112),Z1008,Z1008⟩,⟨(R Z1653 u80 80),(R Z5554 u112 112),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 Z2736 62),Z6456,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z194,Z3850,Z7722,Z194⟩,⟨Z1197,(R Z5121 u107 107),Z1197,Z1197⟩,⟨Z1950,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1950,Z1950⟩,⟨Z2874,Z6608,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R Z5241 u107 107),Z1357,Z1357⟩,⟨(R u45 Z2303 45),Z6054,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3100 124),Z6825,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4404 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1488 93),(R (R Z5357 u84 84) u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z6246,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7587,(R u65 Z32 65)⟩,⟨Z1108,(R Z4706 u112 112),Z1108,Z1108⟩,⟨Z1729,Z5607,Z1729,Z1729⟩,⟨(R Z2784 u126 126),Z6490,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z293,Z3882,Z7811,Z293⟩,⟨(R u8 Z1215 8),Z5147,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2009 103),(R (R Z5856 u107 107) u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2890,Z6672,Z2890,Z2890⟩⟩,⟨⟨Z530,(R Z4253 u84 84),Z530,Z530⟩,⟨Z1386,Z5264,Z1386,Z1386⟩,⟨(R u109 Z2324 109),Z6089,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u61 61),Z6851,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5398 u84 84) u106 106) u112 112),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7635,(R u65 Z66 65)⟩,⟨Z1138,(R Z5073 u84 84),Z1138,Z1138⟩,⟨Z1822,Z5662,Z1822,Z1822⟩,⟨Z2828,Z6528,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z344 103),Z4138,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),(R Z5194 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2043 8),Z5977,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3011,Z6719,Z3011,Z3011⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4296 u84 84) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1413,(R (R Z5298 u107 107) u112 112),Z1413,Z1413⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3278 62),Z6911,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z934,Z4520,Z934,Z934⟩,⟨(R u29 Z1555 29),(R Z5449 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z6392,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3539,Z7493,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,Z7675,(R u1 Z103 1)⟩,⟨Z1170,(R Z5096 u107 107),Z1170,Z1170⟩,⟨Z1924,(R Z5719 u107 107),Z1924,Z1924⟩,⟨Z2851,Z6560,Z2851,Z2851⟩⟩,⟨⟨(R u8 Z366 8),Z4174,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1327,Z5218,Z1327,Z1327⟩,⟨(R Z2158 u44 44),Z6012,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3082 124),Z6800,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z714,Z4336,Z714,Z714⟩,⟨(R u76 Z1451 76),(R (R Z5334 u84 84) u107 107),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2496 49),Z6190,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,Z6981,Z3333,Z3333⟩⟩,⟨⟨Z992,(R Z4556 u100 100),Z992,Z992⟩,⟨(R u93 Z1593 93),(R Z5502 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3585,Z7516,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7567,(R u65 Z20 65)⟩,⟨Z1042,(R Z4672 u106 106),Z1042,Z1042⟩,⟨(R Z1657 u80 80),(R (R Z5572 u107 107) u112 112),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u62 Z2749 62),Z6464,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7733,(R u65 Z232 65)⟩,⟨Z1201,Z5127,Z1201,Z1201⟩,⟨Z1963,(R (R Z5782 u100 100) u112 112),Z1963,Z1963⟩,⟨Z2878,Z6616,Z2878,Z2878⟩⟩,⟨⟨Z478,Z4220,Z478,Z478⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R (R u45 Z2312 45) u61 61),Z6062,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 Z3169 62),Z6831,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u16 Z787 16),Z4422,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1492 93),(R Z5369 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z7107,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7607,(R u1 Z37 1)⟩,⟨Z1117,Z4720,Z1117,Z1117⟩,⟨Z1737,(R Z5613 u100 100),Z1737,Z1737⟩,⟨Z2789,Z6496,Z2789,Z2789⟩⟩,⟨⟨(R Z297 u72 72),Z3886,Z7846,(R Z297 u72 72)⟩,⟨(R u8 Z1221 8),Z5164,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u103 Z2013 103),Z5914,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4260 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1395,(R (R Z5271 u100 100) u107 107),Z1395,Z1395⟩,⟨Z2329,Z6098,Z2329,Z2329⟩,⟨(R Z3237 u61 61),Z6862,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z900,Z4472,Z900,Z900⟩,⟨(R u29 Z1508 29),(R (R Z5411 u84 84) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),Z6357,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7232,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,Z7641,(R u65 Z70 65)⟩,⟨Z1144,(R (R Z5078 u84 84) u100 100),Z1144,Z1144⟩,⟨Z1830,(R Z5675 u112 112),Z1830,Z1830⟩,⟨(R u103 Z2832 103),Z6536,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4146,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1292 93),(R (R Z5201 u84 84) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨Z3018,Z6734,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4309 u84 84),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1424,(R Z5306 u112 112),Z1424,Z1424⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3297 124),Z6951,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z960,(R Z4530 u107 107),Z960,Z960⟩,⟨(R u29 Z1565 29),(R Z5459 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),Z6400,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3563,Z7500,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,Z7681,(R u65 Z117 65)⟩,⟨Z1175,Z5103,Z1175,Z1175⟩,⟨Z1934,(R (R Z5732 u106 106) u107 107),Z1934,Z1934⟩,⟨Z2856,Z6572,Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4187,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1332,Z5224,Z1332,Z1332⟩,⟨(R Z2162 u44 44),Z6020,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3087 124),Z6806,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4354,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5341 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,Z6996,Z3351,Z3351⟩⟩,⟨⟨Z996,(R Z4595 u106 106),Z996,Z996⟩,⟨(R u16 Z1616 16),(R Z5527 u112 112),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2652 u60 60),Z6432,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3594,Z7521,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,Z7576,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z4678 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5592 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2763,Z6476,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z261 8),Z3874,Z7747,(R u8 Z261 8)⟩,⟨Z1205,Z5134,Z1205,Z1205⟩,⟨Z1969,(R (R Z5802 u107 107) u112 112),Z1969,Z1969⟩,⟨Z2882,Z6624,Z2882,Z2882⟩⟩,⟨⟨Z491,(R Z4234 u112 112),Z491,Z491⟩,⟨Z1370,(R Z5253 u112 112),Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z6070,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6838,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4428,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5376 u84 84) u100 100) u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),Z6274,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,Z7127,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7618,(R u1 Z42 1)⟩,⟨Z1122,Z5060,Z1122,Z1122⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5637 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2810 u39 39),Z6504,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z302 8),Z4123,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1236,(R Z5177 u106 106),Z1236,Z1236⟩,⟨(R u103 Z2025 103),Z5954,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2952 62),Z6692,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4272 u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1403,(R Z5279 u107 107),Z1403,Z1403⟩,⟨(R u45 Z2333 45),Z6118,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z6872,Z3261,Z3261⟩⟩,⟨⟨Z908,(R Z4494 u112 112),Z908,Z908⟩,⟨(R u93 Z1528 93),(R Z5426 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,Z6366,Z2575,Z2575⟩,⟨Z3512,Z7312,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,Z7646,(R u1 Z89 1)⟩,⟨Z1148,(R Z5084 u84 84),Z1148,Z1148⟩,⟨(R Z1840 u44 44),(R (R Z5693 u107 107) u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2841,Z6545,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4156,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨(R u103 Z2059 103),Z5992,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 Z3029 124),Z6739,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4316,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5317 u84 84) u100 100),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2424 109),Z6156,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩,⟨⟨Z982,(R Z4535 u112 112),Z982,Z982⟩,⟨(R u29 Z1569 29),(R Z5472 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2613 113),Z6405,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,Z7504,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7686,(R u65 Z127 65)⟩,⟨Z1180,(R Z5109 u107 107),Z1180,Z1180⟩,⟨Z1940,(R Z5739 u107 107),Z1940,Z1940⟩,⟨Z2865,Z6584,Z2865,Z2865⟩⟩,⟨⟨(R u8 Z376 8),Z4194,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1344,(R Z5229 u107 107),Z1344,Z1344⟩,⟨(R Z2210 u44 44),Z6032,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3091 124),Z6813,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4370,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),(R (R Z5346 u84 84) u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7011,Z3359,Z3359⟩⟩,⟨⟨Z1000,(R Z4604 u112 112),Z1000,Z1000⟩,⟨Z1628,(R Z5536 u107 107),Z1628,Z1628⟩,⟨(R u124 Z2665 124),Z6440,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3614,Z7541,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7554,(R u1 Z6 1)⟩,⟨Z1005,(R (R Z4651 u106 106) u107 107),Z1005,Z1005⟩,⟨Z1645,(R (R Z5546 u100 100) u112 112),Z1645,Z1645⟩,⟨(R u113 Z2720 113),Z6450,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3843,Z7707,(R u8 Z160 8)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨Z1947,(R (R Z5756 u100 100) u112 112),Z1947,Z1947⟩,⟨Z2871,Z6597,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5236,Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z6049,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3096 124),Z6821,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4380,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5353 u84 84) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),Z6228,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3418,Z7029,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7583,(R u65 Z29 65)⟩,⟨Z1095,(R Z4694 u112 112),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5602 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2781 u126 126),Z6486,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z290,Z3879,Z7789,Z290⟩,⟨(R u8 Z1211 8),(R Z5142 u107 107),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1975,(R (R Z5843 u106 106) u112 112),Z1975,Z1975⟩,⟨Z2887,Z6660,Z2887,Z2887⟩⟩,⟨⟨(R Z510 u106 106),Z4250,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1383,(R Z5261 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3216,Z6844,Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4450 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5385 u84 84) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z6292,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7631,(R u65 Z63 65)⟩,⟨Z1134,(R Z5068 u112 112),Z1134,Z1134⟩,⟨(R (R Z1815 u100 100) u107 107),Z5654,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2822,Z6520,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z341 103),Z4132,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5186 u112 112),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u124 Z2987 124),Z6712,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4280 u84 84),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1410,(R (R Z5293 u106 106) u112 112),Z1410,Z1410⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6128,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 Z3268 62),Z6893,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4516 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1552 u126 126),(R Z5438 u112 112),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2586 49),Z6382,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3533,Z7390,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,Z7665,(R u1 Z100 1)⟩,⟨Z1161,Z5091,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R (R Z5712 u100 100) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2846,Z6554,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z363 8),(R Z4170 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1321,(R Z5215 u106 106),Z1321,Z1321⟩,⟨Z2144,Z6006,Z2144,Z2144⟩,⟨(R u124 Z3079 124),Z6794,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u76 Z1445 76),(R Z5328 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2492 49),Z6184,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,Z6977,Z3326,Z3326⟩⟩,⟨⟨Z988,Z4551,Z988,Z988⟩,⟨(R u93 Z1590 93),(R (R Z5494 u107 107) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2626,Z6412,Z2626,Z2626⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7560,(R u1 Z16 1)⟩,⟨Z1009,(R (R Z4656 u106 106) u112 112),Z1009,Z1009⟩,⟨Z1654,Z5555,Z1654,Z1654⟩,⟨(R u62 Z2742 62),Z6458,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7725,(R u1 Z195 1)⟩,⟨Z1198,(R Z5122 u112 112),Z1198,Z1198⟩,⟨Z1953,(R (R (R Z5774 u100 100) u107 107) u112 112),Z1953,Z1953⟩,⟨Z2875,Z6610,Z2875,Z2875⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨Z1358,(R Z5242 u112 112),Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z6056,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6826,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z4406,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1489 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),Z6248,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z7084,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7589,(R u65 Z34 65)⟩,⟨Z1111,(R Z4707 u112 112),Z1111,Z1111⟩,⟨Z1733,(R (R Z5610 u100 100) u106 106),Z1733,Z1733⟩,⟨(R Z2785 u126 126),Z6492,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,Z7835,(R Z294 u72 72)⟩,⟨(R u8 Z1217 8),(R (R Z5152 u100 100) u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2010 103),(R Z5859 u107 107),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2892,Z6674,Z2892,Z2892⟩⟩,⟨⟨Z531,(R Z4254 u84 84),Z531,Z531⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6090,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3233 u61 61),Z6852,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z5403 u84 84) u107 107) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z6353,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,Z7219,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7637,(R u65 Z67 65)⟩,⟨Z1140,(R Z5075 u84 84),Z1140,Z1140⟩,⟨Z1824,(R (R Z5666 u100 100) u107 107),Z1824,Z1824⟩,⟨(R u103 Z2829 103),Z6532,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4142,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R Z5196 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨Z3012,Z6723,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z605 76),(R Z4297 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1414,(R Z5299 u107 107),Z1414,Z1414⟩,⟨(R u45 Z2385 45),Z6138,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 Z3279 62),Z6920,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨Z936,(R Z4526 u106 106),Z936,Z936⟩,⟨(R u29 Z1556 29),Z5450,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),Z6394,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3540,Z7495,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,Z7677,(R u1 Z104 1)⟩,⟨Z1171,(R Z5097 u112 112),Z1171,Z1171⟩,⟨Z1925,(R Z5720 u112 112),Z1925,Z1925⟩,⟨Z2852,Z6564,Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4175,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1328,Z5221,Z1328,Z1328⟩,⟨(R Z2159 u44 44),Z6014,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6801,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z715,(R Z4350 u112 112),Z715,Z715⟩,⟨(R u124 Z1452 124),(R (R Z5335 u84 84) u112 112),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2499 49),Z6192,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3335,Z6989,Z3335,Z3335⟩⟩,⟨⟨Z993,(R (R Z4572 u100 100) u112 112),Z993,Z993⟩,⟨(R u93 Z1594 93),Z5510,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2649 u60 60),Z6426,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3589,Z7517,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7570,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z4674 u107 107) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R Z5577 u112 112),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2750,Z6470,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3866,Z7735,Z244⟩,⟨Z1202,(R Z5131 u106 106),Z1202,Z1202⟩,⟨Z1964,(R Z5785 u100 100),Z1964,Z1964⟩,⟨Z2879,Z6617,Z2879,Z2879⟩⟩,⟨⟨(R Z480 u12 12),(R Z4226 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1363,(R Z5248 u100 100),Z1363,Z1363⟩,⟨(R u109 Z2313 109),Z6064,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3175 62),Z6833,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4424,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1493 93),(R Z5372 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,Z7110,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7608,(R u1 Z38 1)⟩,⟨Z1118,(R Z5057 u84 84),Z1118,Z1118⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5620 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2792,Z6498,Z2792,Z2792⟩⟩,⟨⟨Z298,Z3931,Z7848,Z298⟩,⟨Z1223,(R (R Z5172 u106 106) u107 107),Z1223,Z1223⟩,⟨(R u103 Z2019 103),Z5922,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2939 113),Z6682,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4262 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1396,(R (R Z5272 u100 100) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z6100,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z6869,Z3258,Z3258⟩⟩,⟨⟨Z901,(R Z4474 u100 100),Z901,Z901⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5414 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2557 113),Z6358,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,Z7642,(R u65 Z71 65)⟩,⟨Z1145,(R Z5079 u84 84),Z1145,Z1145⟩,⟨Z1831,Z5676,Z1831,Z1831⟩,⟨(R u103 Z2833 103),Z6537,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4147,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1293 93),(R (R Z5202 u84 84) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z5986,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3021 u60 60),Z6735,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4310 u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1435 u60 60),Z5309,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2398 45),Z6150,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3299,Z6959,Z3299,Z3299⟩⟩,⟨⟨Z962,(R Z4531 u107 107),Z962,Z962⟩,⟨(R u29 Z1566 29),Z5460,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2604 113),Z6401,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,Z7501,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7682,(R u65 Z118 65)⟩,⟨Z1177,Z5104,Z1177,Z1177⟩,⟨Z1935,(R (R Z5733 u106 106) u112 112),Z1935,Z1935⟩,⟨Z2858,Z6578,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4188,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1333,(R Z5225 u100 100),Z1333,Z1333⟩,⟨Z2205,Z6024,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6807,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4356,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),Z6202,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,Z6999,Z3352,Z3352⟩⟩,⟨⟨Z997,(R Z4599 u107 107),Z997,Z997⟩,⟨(R u16 Z1623 16),(R Z5532 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2653 u60 60),Z6434,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3595,Z7523,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7577,(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z4680 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z6478,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z262 8),Z3875,Z7761,(R u8 Z262 8)⟩,⟨Z1206,Z5137,Z1206,Z1206⟩,⟨Z1971,(R Z5807 u112 112),Z1971,Z1971⟩,⟨Z2883,Z6628,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z496 76),(R Z4235 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1375,Z5254,Z1375,Z1375⟩,⟨(R u109 Z2317 109),Z6072,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6839,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z830,(R Z4430 u100 100),Z830,Z830⟩,⟨(R u93 Z1497 93),(R (R (R Z5377 u84 84) u100 100) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),Z6276,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z7128,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7622,(R u1 Z43 1)⟩,⟨Z1124,Z5062,Z1124,Z1124⟩,⟨Z1765,(R (R Z5638 u107 107) u112 112),Z1765,Z1765⟩,⟨Z2815,Z6510,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z4124,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1242,(R (R Z5178 u107 107) u112 112),Z1242,Z1242⟩,⟨(R u103 Z2026 103),Z5956,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2953 62),Z6696,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z555,(R (R Z4273 u84 84) u100 100),Z555,Z555⟩,⟨Z1406,(R Z5280 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6120,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,Z6873,Z3263,Z3263⟩⟩,⟨⟨Z926,(R Z4495 u112 112),Z926,Z926⟩,⟨(R u93 Z1529 93),Z5427,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2576 49),Z6368,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3527,Z7320,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,Z7652,(R u1 Z90 1)⟩,⟨Z1152,(R Z5087 u84 84),Z1152,Z1152⟩,⟨(R Z1842 u44 44),(R Z5694 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2842,Z6546,Z2842,Z2842⟩⟩,⟨⟨(R u8 Z359 8),(R Z4164 u106 106),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z5994,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u124 Z3030 124),Z6742,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4318,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5318 u84 84),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u16 Z2455 16),Z6160,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3319,Z6969,Z3319,Z3319⟩⟩,⟨⟨(R Z983 u84 84),(R Z4536 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5474 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3574,Z7506,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,Z7691,(R u65 Z128 65)⟩,⟨Z1181,(R Z5110 u112 112),Z1181,Z1181⟩,⟨Z1941,(R Z5742 u107 107),Z1941,Z1941⟩,⟨Z2866,Z6588,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z408 1),Z4196,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5230 u112 112),Z1347,Z1347⟩,⟨(R Z2211 u44 44),Z6034,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6817,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z750,Z4374,Z750,Z750⟩,⟨(R u29 Z1477 29),(R (R Z5347 u84 84) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3390,Z7015,Z3390,Z3390⟩⟩,⟨⟨Z1001,Z4608,Z1001,Z1001⟩,⟨Z1637,(R Z5537 u112 112),Z1637,Z1637⟩,⟨(R (R Z2677 u84 84) u100 100),Z6442,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3615,Z7542,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7556,(R u1 Z10 1)⟩,⟨Z1006,(R (R Z4652 u106 106) u107 107),Z1006,Z1006⟩,⟨Z1647,(R Z5547 u100 100),Z1647,Z1647⟩,⟨Z2731,Z6452,Z2731,Z2731⟩⟩,⟨⟨(R Z165 u12 12),Z3847,Z7708,(R Z165 u12 12)⟩,⟨Z1195,Z5118,Z1195,Z1195⟩,⟨Z1948,(R Z5757 u100 100),Z1948,Z1948⟩,⟨Z2872,Z6600,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z4204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5237 u100 100),Z1355,Z1355⟩,⟨(R u45 Z2299 45),Z6050,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6823,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z776,(R Z4394 u106 106),Z776,Z776⟩,⟨(R u93 Z1486 93),(R Z5354 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6232,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,Z7030,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z7585,(R u65 Z30 65)⟩,⟨Z1101,(R Z4695 u112 112),Z1101,Z1101⟩,⟨Z1712,(R Z5603 u112 112),Z1712,Z1712⟩,⟨(R Z2782 u126 126),Z6488,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z291,Z3880,Z7807,Z291⟩,⟨(R u8 Z1213 8),(R Z5143 u112 112),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1976,(R (R Z5846 u106 106) u112 112),Z1976,Z1976⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨Z1384,(R Z5262 u107 107),Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3228,Z6848,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5386 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z6349,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,Z7203,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7632,(R u65 Z64 65)⟩,⟨Z1135,Z5069,Z1135,Z1135⟩,⟨Z1819,(R Z5658 u112 112),Z1819,Z1819⟩,⟨(R u103 Z2823 103),Z6524,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4134,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5189,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R (R Z2997 u106 106) u126 126),Z6714,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4293 u84 84) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1411,(R Z5294 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2364 109),Z6130,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3272,Z6896,Z3272,Z3272⟩⟩,⟨⟨(R Z932 u84 84),Z4518,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z6384,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3536,Z7489,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,Z7666,(R u1 Z101 1)⟩,⟨Z1167,Z5093,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5713 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2847,Z6556,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4171 u112 112),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1322,(R Z5216 u107 107),Z1322,Z1322⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨(R u124 Z3080 124),Z6795,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4332 u100 100),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 Z1446 124),(R Z5329 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2493 49),Z6186,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3328,Z6979,Z3328,Z3328⟩⟩,⟨⟨Z990,Z4552,Z990,Z990⟩,⟨(R u93 Z1591 93),(R Z5495 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3581,Z7511,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7565,(R u1 Z18 1)⟩,⟨Z1010,(R Z4658 u106 106),Z1010,Z1010⟩,⟨(R Z1655 u80 80),(R (R Z5567 u106 106) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 Z2743 62),Z6460,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,Z7726,(R u65 Z221 65)⟩,⟨Z1199,Z5123,Z1199,Z1199⟩,⟨Z1961,(R (R Z5775 u100 100) u107 107),Z1961,Z1961⟩,⟨Z2876,Z6612,Z2876,Z2876⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨Z1359,Z5243,Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6829,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4418,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1490 93),(R (R Z5363 u84 84) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z6250,Z2522,Z2522⟩,⟨Z3452,Z7087,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7597,Z35⟩,⟨Z1114,(R Z4708 u112 112),Z1114,Z1114⟩,⟨Z1735,(R (R Z5611 u100 100) u107 107),Z1735,Z1735⟩,⟨(R Z2786 u126 126),Z6493,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z295 u72 72),Z3884,Z7844,(R Z295 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5156 u100 100),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u103 Z2011 103),(R Z5865 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2895 49),Z6676,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4256 u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1391,(R Z5268 u100 100),Z1391,Z1391⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u61 61),Z6857,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z883,Z4468,Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R Z5404 u84 84) u107 107),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z6354,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,Z7227,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7639,(R u65 Z68 65)⟩,⟨Z1142,(R Z5076 u84 84),Z1142,Z1142⟩,⟨Z1825,(R (R Z5667 u100 100) u112 112),Z1825,Z1825⟩,⟨(R u103 Z2830 103),Z6533,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4143,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R Z5197 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),Z5980,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3015,Z6726,Z3015,Z3015⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4298 u84 84),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1415,(R Z5302 u107 107),Z1415,Z1415⟩,⟨(R u45 Z2386 45),Z6140,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u62 Z3280 62),Z6947,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z941,(R Z4527 u106 106),Z941,Z941⟩,⟨(R u29 Z1557 29),(R Z5457 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2591 49),Z6396,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3542,Z7496,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,Z7678,(R u65 Z115 65)⟩,⟨Z1172,Z5101,Z1172,Z1172⟩,⟨Z1930,Z5721,Z1930,Z1930⟩,⟨Z2853,Z6568,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4176,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1329,Z5222,Z1329,Z1329⟩,⟨(R Z2160 u44 44),Z6016,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z3085 124),Z6803,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4351 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5339 u84 84),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u49 Z2505 49),Z6196,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z6991,Z3337,Z3337⟩⟩,⟨⟨Z994,(R Z4576 u100 100),Z994,Z994⟩,⟨(R u93 Z1595 93),(R Z5516 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2650 u60 60),Z6428,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3591,Z7519,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7572,(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z4675 u107 107) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5580 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2754 62),Z6472,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,Z3868,Z7742,Z247⟩,⟨Z1203,(R Z5132 u107 107),Z1203,Z1203⟩,⟨Z1965,(R (R Z5797 u106 106) u112 112),Z1965,Z1965⟩,⟨Z2880,Z6618,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z486 76),(R Z4227 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1368,(R Z5251 u106 106),Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z6066,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3176 62),Z6834,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4426,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1494 93),(R (R Z5373 u84 84) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z6264,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z7112,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7610,(R u1 Z39 1)⟩,⟨Z1119,Z5058,Z1119,Z1119⟩,⟨(R (R Z1760 u100 100) u106 106),Z5621,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2796,Z6500,Z2796,Z2796⟩⟩,⟨⟨(R Z299 u72 72),Z3958,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1229,(R (R Z5173 u106 106) u112 112),Z1229,Z1229⟩,⟨(R u103 Z2022 103),Z5930,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,Z6684,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z543 76),(R Z4266 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1400,(R Z5273 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2331 45),Z6106,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,Z6870,Z3259,Z3259⟩⟩,⟨⟨Z906,Z4479,Z906,Z906⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5420,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2558 113),Z6360,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3508,Z7285,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z87,Z3774,Z7643,Z87⟩,⟨Z1146,(R (R Z5082 u84 84) u107 107),Z1146,Z1146⟩,⟨Z1834,(R (R Z5688 u106 106) u112 112),Z1834,Z1834⟩,⟨Z2835,Z6538,Z2835,Z2835⟩⟩,⟨⟨(R u8 Z356 8),Z4148,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1304,(R (R Z5203 u84 84) u112 112),Z1304,Z1304⟩,⟨(R u8 Z2049 8),Z5988,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z3023 u60 60),Z6736,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4312 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5313 u84 84),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6152,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3308 124),Z6960,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z979,(R Z4532 u107 107),Z979,Z979⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,Z7502,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,Z7683,(R u65 Z125 65)⟩,⟨Z1178,Z5106,Z1178,Z1178⟩,⟨Z1936,(R Z5737 u106 106),Z1936,Z1936⟩,⟨Z2859,Z6580,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z372 8),(R Z4190 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1335,Z5226,Z1335,Z1335⟩,⟨Z2206,Z6028,Z2206,Z2206⟩,⟨(R u124 Z3089 124),Z6810,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z722,Z4366,Z722,Z722⟩,⟨(R u29 Z1471 29),(R Z5343 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2509 113),Z6204,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,Z7001,Z3355,Z3355⟩⟩,⟨⟨Z998,(R Z4602 u112 112),Z998,Z998⟩,⟨Z1624,Z5533,Z1624,Z1624⟩,⟨(R Z2654 u60 60),Z6436,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3596,Z7531,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7578,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R Z4691 u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5594,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2772,Z6480,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z263 8),Z3876,Z7770,(R u8 Z263 8)⟩,⟨(R u8 Z1207 8),(R Z5138 u100 100),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1972,(R Z5810 u112 112),Z1972,Z1972⟩,⟨Z2884,Z6654,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z497 76),(R Z4236 u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1380,Z5257,Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z6078,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6840,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4435,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5378 u84 84) u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),Z6280,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7625,(R u1 Z44 1)⟩,⟨Z1127,(R Z5063 u100 100),Z1127,Z1127⟩,⟨(R Z1788 u39 39),(R Z5643 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2816 103),Z6512,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4126 u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5179 u107 107),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2027 103),Z5958,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2965 62),Z6700,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4275 u84 84) u100 100),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1407,Z5281,Z1407,Z1407⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6122,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3264,Z6876,Z3264,Z3264⟩⟩,⟨⟨Z927,(R Z4496 u112 112),Z927,Z927⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6372,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3528,Z7332,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,Z7654,(R u1 Z91 1)⟩,⟨Z1154,Z5088,Z1154,Z1154⟩,⟨Z1871,(R Z5697 u107 107),Z1871,Z1871⟩,⟨Z2843,Z6548,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z360 8),(R Z4166 u107 107),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1311,Z5210,Z1311,Z1311⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),Z6743,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R (R Z5321 u84 84) u107 107),Z1440,Z1440⟩,⟨(R Z2456 u44 44),Z6164,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩,⟨⟨(R Z984 u84 84),Z4538,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5476 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,Z7507,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,Z7699,(R u65 Z129 65)⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨Z1943,(R Z5743 u112 112),Z1943,Z1943⟩,⟨Z2867,Z6589,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z421 1),Z4198,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1348,Z5231,Z1348,Z1348⟩,⟨(R Z2212 u44 44),Z6036,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3093 124),Z6818,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4375,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1478 29),(R Z5348 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2513 113),Z6218,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,Z7022,Z3393,Z3393⟩⟩,⟨⟨Z1002,Z4618,Z1002,Z1002⟩,⟨Z1639,Z5538,Z1639,Z1639⟩,⟨Z2681,Z6444,Z2681,Z2681⟩,⟨Z3619,Z7543,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3639,Z7558,(R u1 Z11 1)⟩,⟨Z1007,(R (R Z4654 u106 106) u112 112),Z1007,Z1007⟩,⟨Z1650,(R Z5550 u100 100),Z1650,Z1650⟩,⟨Z2734,Z6454,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3848,Z7718,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1196,(R Z5120 u106 106),Z1196,Z1196⟩,⟨Z1949,(R Z5760 u100 100),Z1949,Z1949⟩,⟨Z2873,Z6606,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5240 u106 106),Z1356,Z1356⟩,⟨(R u45 Z2301 45),Z6052,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6824,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4402 u112 112),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1487 93),(R (R Z5356 u84 84) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),Z6244,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7586,(R u65 Z31 65)⟩,⟨Z1107,(R Z4696 u112 112),Z1107,Z1107⟩,⟨Z1723,Z5604,Z1723,Z1723⟩,⟨Z2783,Z6489,Z2783,Z2783⟩⟩,⟨⟨Z292,Z3881,Z7810,Z292⟩,⟨Z1214,Z5144,Z1214,Z1214⟩,⟨(R u103 Z2004 103),(R (R Z5853 u107 107) u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2889,Z6668,Z2889,Z2889⟩⟩,⟨⟨Z525,Z4252,Z525,Z525⟩,⟨Z1385,(R Z5263 u112 112),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z6088,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,Z6850,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5389 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2551 113),Z6350,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7207,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,Z7633,(R u65 Z65 65)⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨Z1821,Z5659,Z1821,Z1821⟩,⟨(R u103 Z2827 103),Z6526,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,⟨Z1254,(R Z5193 u84 84),Z1254,Z1254⟩,⟨Z2042,Z5976,Z2042,Z2042⟩,⟨Z2999,Z6717,Z2999,Z2999⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4294 u84 84) u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1412,(R Z5297 u106 106),Z1412,Z1412⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),Z6132,(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,⟨Z3274,Z6906,Z3274,Z3274⟩⟩,⟨⟨(R Z933 u84 84),Z4519,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5447 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z6386,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3538,Z7490,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,Z7674,(R u1 Z102 1)⟩,⟨Z1169,(R Z5095 u106 106),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5718 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2849,Z6557,Z2849,Z2849⟩⟩,⟨⟨(R u8 Z365 8),(R Z4172 u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1323,(R Z5217 u112 112),Z1323,Z1323⟩,⟨(R Z2157 u44 44),Z6010,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6798,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z696,Z4334,Z696,Z696⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z5330 u84 84) u100 100),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2495 49),Z6188,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3331,Z6980,Z3331,Z3331⟩⟩,⟨⟨Z991,(R Z4555 u100 100),Z991,Z991⟩,⟨(R u93 Z1592 93),(R Z5499 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2644,Z6418,Z2644,Z2644⟩,⟨Z3582,Z7514,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7566,(R u65 Z19 65)⟩,⟨Z1014,(R Z4671 u106 106),Z1014,Z1014⟩,⟨(R Z1656 u80 80),(R Z5571 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 Z2748 62),Z6462,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,Z7729,(R u65 Z226 65)⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨Z1962,(R (R Z5779 u100 100) u112 112),Z1962,Z1962⟩,⟨Z2877,Z6614,Z2877,Z2877⟩⟩,⟨⟨Z469,Z4219,Z469,Z469⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u45 Z2308 45),Z6060,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6830,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4420,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1491 93),(R (R Z5368 u84 84) u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6252,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7606,(R u1 Z36 1)⟩,⟨Z1116,Z4718,Z1116,Z1116⟩,⟨Z1736,(R (R Z5612 u100 100) u112 112),Z1736,Z1736⟩,⟨Z2787,Z6494,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z3885,Z7845,(R Z296 u72 72)⟩,⟨(R u8 Z1220 8),(R Z5160 u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u103 Z2012 103),Z5874,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2933 113),Z6678,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4258 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1394,(R (R Z5270 u100 100) u106 106),Z1394,Z1394⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u61 61),Z6858,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5408 u84 84) u112 112),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2555 113),Z6356,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,Z7228,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,Z7640,(R u65 Z69 65)⟩,⟨Z1143,(R Z5077 u84 84),Z1143,Z1143⟩,⟨Z1828,(R Z5671 u100 100),Z1828,Z1828⟩,⟨Z2831,Z6534,Z2831,Z2831⟩⟩,⟨⟨(R Z347 u72 72),Z4144,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),Z5982,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z3017,Z6729,Z3017,Z3017⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4300 u84 84),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1418,(R Z5303 u112 112),Z1418,Z1418⟩,⟨(R u45 Z2394 45),Z6146,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3295 124),Z6948,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z959,(R Z4528 u106 106),Z959,Z959⟩,⟨(R u29 Z1564 29),(R Z5458 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),Z6398,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z7498,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,Z7680,(R u65 Z116 65)⟩,⟨Z1173,Z5102,Z1173,Z1173⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨Z2855,Z6570,Z2855,Z2855⟩⟩,⟨⟨(R u8 Z369 8),Z4186,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1330,Z5223,Z1330,Z1330⟩,⟨Z2161,Z6017,Z2161,Z2161⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6805,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4352 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5340 u84 84),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2506 113),Z6198,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z6993,Z3339,Z3339⟩⟩,⟨⟨Z995,(R Z4588 u100 100),Z995,Z995⟩,⟨Z1606,(R Z5526 u107 107),Z1606,Z1606⟩,⟨Z2651,Z6430,Z2651,Z2651⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7575,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R (R Z4676 u107 107) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,Z6474,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z250 8),Z3873,Z7743,(R u8 Z250 8)⟩,⟨(R u8 Z1204 8),(R Z5133 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1966,(R Z5801 u106 106),Z1966,Z1966⟩,⟨Z2881,Z6620,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z488 76),(R Z4228 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1369,(R Z5252 u107 107),Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6836,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u16 Z793 16),Z4427,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5375 u84 84) u100 100) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z7113,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7611,(R u1 Z41 1)⟩,⟨Z1121,Z5059,Z1121,Z1121⟩,⟨(R Z1761 u100 100),(R (R Z5633 u106 106) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2809,Z6502,Z2809,Z2809⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨Z1231,(R Z5174 u106 106),Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z5950,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2946,Z6688,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z544 76),(R Z4270 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1402,(R Z5276 u100 100),Z1402,Z1402⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6108,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3260,Z6871,Z3260,Z3260⟩⟩,⟨⟨Z907,(R Z4488 u106 106),Z907,Z907⟩,⟨(R u93 Z1527 93),Z5422,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩,⟨Z3510,Z7308,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7644,Z88⟩,⟨Z1147,(R (R Z5083 u84 84) u112 112),Z1147,Z1147⟩,⟨Z1837,(R Z5689 u106 106),Z1837,Z1837⟩,⟨Z2840,Z6540,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z357 8),(R Z4152 u100 100),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1307,(R Z5207 u84 84),Z1307,Z1307⟩,⟨(R u8 Z2050 8),Z5990,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u124 Z3026 124),Z6738,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5316 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6154,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3314 u112 112) u126 126),Z6963,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z980,(R Z4534 u112 112),Z980,Z980⟩,⟨(R u29 Z1568 29),(R (R Z5468 u100 100) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3570,Z7503,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,Z7684,(R u65 Z126 65)⟩,⟨Z1179,(R Z5108 u106 106),Z1179,Z1179⟩,⟨Z1937,(R (R Z5738 u107 107) u112 112),Z1937,Z1937⟩,⟨Z2864,Z6582,Z2864,Z2864⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4192 u84 84),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1341,(R Z5228 u106 106),Z1341,Z1341⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6812,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨(R u29 Z1473 29),(R (R Z5345 u84 84) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨Z999,(R Z4603 u112 112),Z999,Z999⟩,⟨(R u16 Z1625 16),(R Z5535 u106 106),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u124 Z2659 124),Z6438,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3613,Z7540,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7580,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R Z4692 u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2773,Z6482,Z2773,Z2773⟩⟩,⟨⟨Z281,Z3877,Z7771,Z281⟩,⟨Z1208,Z5139,Z1208,Z1208⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨Z2885,Z6656,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z499 76),Z4238,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1381,(R Z5258 u100 100),Z1381,Z1381⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6842,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4447 u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5381 u84 84) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z6286,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7139,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7626,(R u1 Z45 1)⟩,⟨Z1132,(R Z5066 u106 106),Z1132,Z1132⟩,⟨Z1789,(R Z5646 u112 112),Z1789,Z1789⟩,⟨(R u103 Z2819 103),Z6514,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4128 u84 84),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5182 u107 107),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2028 103),Z5960,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2970 u60 60),Z6704,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4276 u84 84) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1408,Z5284,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6124,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u62 Z3266 62),Z6887,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z928,Z4498,Z928,Z928⟩,⟨(R u93 Z1532 93),Z5434,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2578 49),Z6378,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3530,Z7341,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,Z7661,(R u1 Z92 1)⟩,⟨Z1155,Z5089,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5698 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2844,Z6550,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4167 u107 107),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨Z2107,Z5998,Z2107,Z2107⟩,⟨(R u124 Z3034 124),Z6761,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4326,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1442 76),(R (R Z5322 u84 84) u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2490 49),Z6168,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩,⟨⟨(R Z985 u84 84),Z4539,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5489 u106 106) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),Z6409,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3577,Z7508,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7702,(R u65 Z130 65)⟩,⟨Z1184,Z5114,Z1184,Z1184⟩,⟨Z1945,(R Z5746 u112 112),Z1945,Z1945⟩,⟨Z2868,Z6592,Z2868,Z2868⟩⟩,⟨⟨Z429,Z4200,Z429,Z429⟩,⟨Z1350,Z5234,Z1350,Z1350⟩,⟨Z2215,Z6046,Z2215,Z2215⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6819,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4376,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5351 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,Z7025,Z3395,Z3395⟩⟩,⟨⟨Z1003,Z4619,Z1003,Z1003⟩,⟨Z1641,Z5541,Z1641,Z1641⟩,⟨(R u49 Z2682 49),Z6446,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34649 ok34649)
