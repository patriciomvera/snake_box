import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s21242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620399390744) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 963853890657894424) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118384) (lf 1269792) (lf 869299194305118384) (lf 869299194305118384)) (lf 1908841)) (node (node (lf 9731907717) (lf 107212987695134) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 1144001175227203614) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 1130534361642156102) (lf 14027382927) (lf 14027382927)) (lf 139104664576181)) (node (node (lf 7674638247921714299016) (lf 10939662432) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 9371846809433940754486) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 828744798566613014) (lf 48934106603545) (lf 48934106603545)) (lf 1040481)) (node (node (lf 18143619768329) (lf 105562780860480) (lf 18143619768329) (lf 18143619768329)) (node (lf 864792845495992472) (lf 16845438984) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523620447) (lf 130856380121176) (lf 8523620447) (lf 8523620447)) (lf 3178801))) (node (node (node (lf 1335443) (lf 13087408224) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 774704904257503260) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 1107975678689460260) (lf 13490512007) (lf 13490512007)) (lf 110016824881924623227781164)) (node (node (lf 9887797121270128132100) (lf 1135001675037114412) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 7969660047360073564168) (lf 62128917192777) (lf 62128917192777)) (lf 140204310421687)) (node (node (lf 86321931657363) (lf 864774701003046936) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 954868680561950784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307448473) (lf 792724797103849504) (lf 119311307448473) (lf 119311307448473)) (lf 3187075)) (node (node (lf 101715094462613) (lf 9664594016) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 891797947766325260) (lf 2056363) (lf 2056363)) (lf 843843) (lf 3522875))) (node (node (node (lf 1105927) (lf 954870333587488792) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 954848890426392604) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035271) (lf 891809493645049904) (lf 128107132035271) (lf 128107132035271)) (lf 17114718443)) (node (node (lf 6346382602072256233604) (lf 107214464090164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 9371765740242601426990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 792710503452639244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 860249)) (node (node (lf 7822230220957885309074) (lf 1134992877669023772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 9371900864724097204300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1062958370958917664) (lf 1810643) (lf 1810643)) (lf 3277079)) (node (node (lf 18143888187405) (lf 711652311524687896) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 1130534357884059662) (lf 12685058221) (lf 12685058221)) (lf 7315726437) (lf 3424597))) (node (node (node (lf 13355835527) (lf 89620667432988) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 7379562407478526738462) (lf 15637815433) (lf 15637815433)) (node (lf 59928820162573) (lf 13959913552) (lf 59928820162573) (lf 59928820162573)) (lf 62129722499121)) (node (node (lf 11745239183) (lf 107215269527616) (lf 11745239183) (lf 11745239183)) (node (lf 12953460911) (lf 9371765743541136310324) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 792714901499150356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139548160517701820)) (node (node (lf 100615582834823) (lf 1135001673762045996) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 1144031961552912470) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 127555160834096) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 86441664369572614550798350) (lf 7527136356769936703512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 1130500273559961622) (lf 12953575607) (lf 12953575607)) (lf 7449927751) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 89620802043934) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1134990677303361560) (lf 1368227) (lf 1368227)) (node (lf 106115624272048) (lf 127553751547936) (lf 106115624272048) (lf 106115624272048)) (lf 16040960235)) (node (node (lf 110511187435657) (lf 1144003926154002462) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 783720900679024684) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040681671) (lf 1044949473161969744) (lf 16040681671) (lf 16040681671)) (lf 134705544077493)) (node (node (lf 10134659219) (lf 139648916504672) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 963870383332311094) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 7305658333195195957270) (lf 48934106505241) (lf 48934106505241)) (lf 8523620417)) (node (node (lf 31338296188949) (lf 109960827240520) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 1130531058946473992) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 8781695132953935151192) (lf 8523603999) (lf 8523603999)) (lf 3375413))) (node (node (node (lf 872488965) (lf 139648916652158) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9371765730346996776988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 16845684774) (lf 1646665) (lf 1646665)) (lf 139104127590605)) (node (node (lf 95118293049483) (lf 900815593925050414) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 963864884700430380) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399313) (lf 828737101985218568) (lf 14027399313) (lf 14027399313)) (lf 135805189939383)) (node (node (lf 117108525670547) (lf 83572548304920) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 105560633245760) (lf 1499191) (lf 1499191)) (node (lf 119311240331416) (lf 11811553312) (lf 119311240331416) (lf 119311240331416)) (lf 3514795)) (node (node (lf 119309428007061) (lf 139647641436272) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575917) (lf 1062934733606715404) (lf 4362575917) (lf 4362575917)) (lf 1876163) (lf 3440961))) (node (node (node (lf 4764803079) (lf 1134996726496591896) (lf 4764803079) (lf 4764803079)) (node (lf 15637815463) (lf 1144000075715575836) (lf 15637815463) (lf 15637815463)) (node (lf 128107668971721) (lf 1044931880975925296) (lf 128107668971721) (lf 128107668971721)) (lf 17114718383)) (node (node (lf 7527046286980775231620) (lf 1135014320561684532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 9371810776238875213870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007239381) (lf 108861046964236) (lf 134705007239381) (lf 134705007239381)) (lf 1040507)) (node (node (lf 30238650343447) (lf 864777999537930270) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1135019264605814860) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1071975465952673824) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 774702706307989528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 747682760227078164) (lf 16980091053) (lf 16980091053)) (lf 7852564517) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 1134996726765027356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044931881714614408) (lf 9298023791147809767454) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12249124504285802504204) (lf 16846225512) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16577896691)) (node (node (lf 11745353871) (lf 918844288233209928) (lf 11745353871) (lf 11745353871)) (node (lf 11879686289) (lf 918833287546896436) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1062930883167911956) (lf 119311441649815) (lf 119311441649815)) (lf 115457101795695841518534718)) (node (node (lf 118208171532435) (lf 95667176079406) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 1144052852273938528) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 108863999754296) (lf 8389369933) (lf 8389369933)) (lf 3260711)) (node (node (lf 999903581552459926) (lf 9298023787849274884120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 891797948437413910) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 107214061830190) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 7084261378811794538524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 747687708499165220) (lf 1630403) (lf 1630403)) (lf 16040943787)) (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 819749696624312364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074081079438) (lf 1071975468972752984) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1103514964915290292)) (node (node (lf 14161207443) (lf 139648916504688) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 1144014369366736950) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385289) (lf 7969822184643240591382) (lf 5973385289) (lf 5973385289)) (lf 8389533793)) (node (node (lf 48932092846101) (lf 112159850496076) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 698136016963354636) (lf 1564851) (lf 1564851)) (lf 2089183) (lf 3359031))) (node (node (node (lf 2483134469) (lf 734173610880778264) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 864776897878818844) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745223) (lf 972868789379727398) (lf 57730333745223) (lf 57730333745223)) (lf 1135037413930598604)) (node (node (lf 112709673787525) (lf 95665028186147) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770711055) (lf 1135001672419770412) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 9002803816279254106120) (lf 5839167571) (lf 5839167571)) (lf 1112522164304265398)) (node (node (lf 117108257235077) (lf 774704907478728732) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 1144019866925006912) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 1098975073886666784) (lf 778323) (lf 778323)) (lf 3293449)) (node (node (lf 1269787) (lf 7526974227183351070744) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 738675560569667598) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 3227975))) (node (node (node (lf 4764917767) (lf 878288799225069596) (lf 4764917767) (lf 4764917767)) (node (lf 12416589989) (lf 774706004842872862) (lf 12416589989) (lf 12416589989)) (node (lf 972891882211819656) (lf 16845832248) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856946225)) (node (node (lf 1215988393071165446) (lf 1135007172595253302) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62126769446959) (lf 954858786031042606) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217428) (lf 666610812324053006) (lf 990910679573217428) (lf 990910679573217428)) (lf 2056427)) (node (node (lf 47832447049751) (lf 1144001176435408926) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 116555749523540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 118758262374436) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 990895282651873428) (lf 6715425574329711493144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1044920335634071572) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 783715955963707422) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 9371846796239801221150) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 16846323828) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 114908697059469) (lf 112163273179212) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 963869283820683316) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 9002803822876323872788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1148555360443547838)) (node (node (lf 6715326495144419672198) (lf 98965711093812) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 698134917183275016) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353237) (lf 8560262128882793775160) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 35736342749213) (lf 9371846792941266337816) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 1071941933532561430) (lf 17114325167) (lf 17114325167)) (lf 15638257831) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 107215269789760) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 711654510547943452) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 972867689868099620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 68727060930605)) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 864785692898099244) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1130538762373087342) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 702645114417414168) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 900825486107148352) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 792723697592205344) (lf 5973286937) (lf 5973286937)) (lf 925761)) (node (node (lf 48932092846089) (lf 116557897007188) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 747682759690207244) (lf 1466539) (lf 1466539)) (lf 53332287299617) (lf 3359035))) (node (node (node (lf 11074084997) (lf 810737553325326360) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 918820093407363100) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (lf 1135037413527748780)) (node (node (lf 95118293049477) (lf 1144009973803499566) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 7084369475098456277038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 127552476479496) (lf 16309215443) (lf 16309215443)) (lf 7986815033)) (node (node (lf 117110136348821) (lf 900805697045331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 1135017065582428232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 13288128544) (lf 680011) (lf 680011)) (lf 3293453)) (node (node (lf 1302683) (lf 7084261376612771282968) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 936833944174329870) (lf 12953559221) (lf 12953559221)) (lf 1925283) (lf 3457357))) (node (node (node (lf 11208302727) (lf 878297595318222876) (lf 11208302727) (lf 11208302727)) (node (lf 15637880997) (lf 810734800788160542) (lf 15637880997) (lf 15637880997)) (node (lf 1679563) (lf 1130534360702631992) (lf 1679563) (lf 1679563)) (lf 7584210993)) (node (node (lf 87420906365063) (lf 954870336271843392) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369155863667154990) (lf 1135002771931398190) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098999269854716052) (lf 118756785979406) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139104664527037)) (node (node (lf 100615582834835) (lf 900814493138354220) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 1144030862041284692) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 101166881374256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 18144022421519) (lf 7084369463003828371480) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341879) (lf 747682760361295894) (lf 8523341879) (lf 8523341879)) (lf 7449944167) (lf 3211625))) (node (node (node (lf 9731907719) (lf 918823944785068062) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 963857189192777758) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 972886381565771846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566517)) (node (node (lf 114910844559501) (lf 116561319690324) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 1135006070466281524) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 8560262109091584475156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523849841)) (node (node (lf 7896026205551489900678) (lf 100065222590518) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 792718755695558664) (lf 12953526453) (lf 12953526453)) (node (lf 16980353181) (lf 118761215164496) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 53330676293663) (lf 7896161310237346398232) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543153) (lf 91269867290656) (lf 4362543153) (lf 4362543153)) (lf 16577781959) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 107212585435160) (lf 155653) (lf 155653)) (node (lf 303139) (lf 9298122867041077215256) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 108862053597216) (lf 869299194305118384) (lf 869299194305118384)) (lf 13282160193960349040712)) (node (node (lf 10268778629) (lf 107212987826206) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 1134993975838375966) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845521) (lf 1098987171132375110) (lf 16040845521) (lf 16040845521)) (lf 139104664461525)) (node (node (lf 936845489248256136) (lf 13087146080) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 29140480991253) (lf 918834387058524214) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288983) (lf 972859988789952534) (lf 6510288983) (lf 6510288983)) (lf 1040449)) (node (node (lf 31338296188951) (lf 1144019868133081152) (lf 31338296188951) (lf 31338296188951)) (node (lf 499763) (lf 1130512367248523272) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 135254426697816) (lf 6510338079) (lf 6510338079)) (lf 3211569))) (node (node (node (lf 1597587) (lf 10939924592) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 783712104586002460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 792724804284579878) (lf 15503909063) (lf 15503909063)) (lf 139104127639757)) (node (node (lf 86321394720907) (lf 1144008874291871788) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709976289488486540) (lf 9298077842039919706156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513271052884082760) (lf 9002677715489687502856) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 140204310323415)) (node (node (lf 99516071190675) (lf 900803498022076440) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 954868681635692608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374647496) (lf 1062940778772611104) (lf 119311374647496) (lf 119311374647496)) (lf 3195139)) (node (node (lf 119307280507029) (lf 138548129792096) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 936833944040112140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892581) (lf 3350935))) (node (node (node (lf 1006706695) (lf 89620398997528) (lf 1006706695) (lf 1006706695)) (node (lf 15637733541) (lf 963856089681149980) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906183) (lf 1130512369932877872) (lf 128107668906183) (lf 128107668906183)) (lf 140203773485231)) (node (node (lf 7526974222789667537028) (lf 98966986162228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 7527136368864564609070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879316) (lf 1062926485121400844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 860217)) (node (node (lf 7822230218758660702340) (lf 1144000076923781148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 963882477960216652) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 972891874627551264) (lf 1810635) (lf 1810635)) (lf 3375385)) (node (node (lf 51129505521685) (lf 7084324427007554584600) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685058205) (lf 1098963530759962638) (lf 12685058205) (lf 12685058205)) (lf 7852597349) (lf 3490133))) (node (node (node (lf 11208417415) (lf 107212853477404) (lf 11208417415) (lf 11208417415)) (node (lf 15637880969) (lf 7527136360068471586846) (lf 15637880969) (lf 15637880969)) (node (lf 12249124497688531386380) (lf 14496784472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584161841)) (node (node (lf 10671480971) (lf 1135012670153392192) (lf 10671480971) (lf 10671480971)) (node (lf 11879702673) (lf 864790090944610356) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215052822) (lf 828743699054985236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9335178535360133824700)) (node (node (lf 118207768879239) (lf 864786795630952494) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 9372081014206750490710) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 8707800048277673082928) (lf 6510321693) (lf 6510321693)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 7822284261949826400280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1130504671606538262) (lf 12953575599) (lf 12953575599)) (lf 7449927719) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 107212988088350) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 1143997876692320280) (lf 1400995) (lf 1400995)) (node (lf 106115490054320) (lf 129752774836256) (lf 106115490054320) (lf 106115490054320)) (lf 15906726091)) (node (node (lf 13490069641) (lf 783720904101576748) (lf 13490069641) (lf 13490069641)) (node (lf 59926403915789) (lf 7527082324569524437036) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040648847) (lf 1071971070926241872) (lf 16040648847) (lf 16040648847)) (lf 1135041812513980628)) (node (node (lf 12013707411) (lf 139651063988320) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 9371909859828724056118) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 9002758787979561713686) (lf 5973401625) (lf 5973401625)) (lf 1024113)) (node (node (lf 48930482233365) (lf 109960827371592) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548459) (lf 1071941932593037320) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 9003074076237361938520) (lf 1827031) (lf 1827031)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 139651064135806) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 7379562406379015110684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 891803996086911014) (lf 48933703852103) (lf 48933703852103)) (lf 139104127590573)) (node (node (lf 112710479093899) (lf 918829992434565166) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 963864885774172204) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724066449) (lf 972852292208558088) (lf 114912724066449) (lf 114912724066449)) (lf 1144050111280365782)) (node (node (lf 99516339658901) (lf 1134990678645768216) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 1135012667535917120) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 972874282441244704) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 119309428007049) (lf 5829873772398985314328) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575901) (lf 1071941932861472780) (lf 4362575901) (lf 4362575901)) (lf 1876131) (lf 3547567))) (node (node (node (lf 2617368583) (lf 1135014318682636312) (lf 2617368583) (lf 2617368583)) (node (lf 12416508041) (lf 1134992876326748188) (lf 12416508041) (lf 12416508041)) (node (lf 119311039013001) (lf 1107982273275625499) (lf 119311039013001) (lf 119311039013001)) (lf 1144045712696983726)) (node (node (lf 7527046286980976582788) (lf 1144013272338382900) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 900815590502498350) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 118756651761676) (lf 121510599237781) (lf 121510599237781)) (lf 2072827)) (node (node (lf 47830836387863) (lf 900806796556959774) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1144026463994773580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1098997064119549984) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 85837127663780156267462668) (lf 7084333434206809341976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 10403086356) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 3424599))) (node (node (node (lf 1122313) (lf 1144003926019784732) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 9371810767442782191646) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306960662733) (lf 15838961772) (lf 130306960662733) (lf 130306960662733)) (lf 16443662547)) (node (node (lf 6420178585566483398790) (lf 109964249923656) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751766673) (lf 954862083492184116) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415255) (lf 1098959680723746836) (lf 135804250415255) (lf 135804250415255)) (lf 140204310388927)) (node (node (lf 100615985488007) (lf 95667176210478) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 1144052852273938544) (lf 4362543129) (lf 4362543129)) (node (lf 6241755165) (lf 114361557975096) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 999903581552459918) (lf 9371810764144247308312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 936833944711200790) (lf 12819292319) (lf 12819292319)) (lf 16040927463) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 98966986424372) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 7379409283991684235292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 11007123492) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610)) (node (node (lf 9597722763) (lf 878307491996762156) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 819749697698054188) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065159822) (lf 1071984265065775208) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 139651063988336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1135007169977909302) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 118757322850326) (lf 5973385241) (lf 5973385241)) (lf 8389533761)) (node (node (lf 31338296188937) (lf 112159850627148) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564843) (lf 698140415009931276) (lf 1564843) (lf 1564843)) (lf 1826975) (lf 3408183))) (node (node (node (lf 2483200005) (lf 878288798956634136) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 9371810766343270563868) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 1044926383417786406) (lf 48933166964745) (lf 48933166964745)) (lf 1135037413930598572)) (node (node (lf 95118293082253) (lf 95665028358190) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 1144008871808729132) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 7969822176946659196936) (lf 14430150867) (lf 14430150867)) (lf 1144050110474928310)) (node (node (lf 117110136316053) (lf 783712106733486108) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258023) (lf 9372081002112122585152) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 1107982273275625504) (lf 778315) (lf 778315)) (lf 3326217)) (node (node (lf 237595) (lf 7895909108658213191704) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 747682759824424974) (lf 4094009373) (lf 4094009373)) (lf 1892515) (lf 3293511))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 4765048839) (lf 4765048839)) (node (lf 11879620745) (lf 7084333437505344225310) (lf 11879620745) (lf 11879620745)) (node (lf 1044949476249747592) (lf 1130512370469748792) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7584211049)) (node (node (lf 1215997189164187654) (lf 1144014371850010678) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 62126769446957) (lf 95665028595758) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 9002677718788222386190) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 783720902826508332) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1135023662652194900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 9003074047650059616292) (lf 2056403) (lf 2056403)) (lf 3522845)) (node (node (lf 990895282651873420) (lf 7084360455804573614104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 1071941933398343700) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3408225))) (node (node (node (lf 1188989885655097350) (lf 810737553727979550) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3154485291) (lf 918821192918990878) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815690) (lf 16510050422) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9224480056519836713138)) (node (node (lf 97316511015049) (lf 1144026466477916236) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 98963563479092) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 7969822183543728963604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1148555359906676926)) (node (node (lf 7895918115861830975622) (lf 1135006071808557108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526455) (lf 738675560167014408) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 114362497499206) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 53328528793629) (lf 7896125281440327368728) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 1130534358420930582) (lf 17114325151) (lf 17114325151)) (lf 16577847527) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 109964250185800) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 9297870667660967264284) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1044925283906158628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722466349)) (node (node (lf 1155085) (lf 94568939520044) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 864785693971841068) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1130538762775740532) (lf 53331750395977) (lf 53331750395977)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 711652313672171544) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 9298059838636526469184) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764553) (lf 972867685371379744) (lf 119311441764553) (lf 119311441764553)) (lf 794689)) (node (node (lf 84628054252200188107210772) (lf 116557897138260) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466523) (lf 792718755963994124) (lf 1466523) (lf 1466523)) (lf 6510223393) (lf 3391803))) (node (node (node (lf 10000375941) (lf 819744752580083736) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 9298077833243826683932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1130538757541249062) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 112710479093893) (lf 819754099167117364) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221903) (lf 7896026214343152943150) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 9002983960264349253640) (lf 14430134419) (lf 14430134419)) (lf 958569)) (node (node (lf 117110136283269) (lf 918820095554846748) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 1144024264971386952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 14496235552) (lf 1007699) (lf 1007699)) (lf 3162383)) (node (node (lf 1269907) (lf 7379409281792660979736) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 972862741193359374) (lf 12953559213) (lf 12953559213)) (lf 1990851) (lf 3490125))) (node (node (node (lf 13355786375) (lf 810737553593761820) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 7527091324072197799966) (lf 15637717129) (lf 15637717129)) (node (lf 15772262603) (lf 1130538758749208632) (lf 15772262603) (lf 15772262603)) (lf 62129856716849)) (node (node (lf 9731956871) (lf 105564055797824) (lf 9731956871) (lf 9731956871)) (node (lf 1369155863667154988) (lf 1144009971320356910) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1761367) (lf 8560262105793049591822) (lf 1761367) (lf 1761367)) (lf 1139548161054703836)) (node (node (lf 118207768879251) (lf 918828891647868972) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 117655261151318) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 9002839867066505691184) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 86440483642843358226989070) (lf 819738701508034584) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228243487) (lf 1130494776001740822) (lf 4228243487) (lf 4228243487)) (lf 7986815079) (lf 3309929))) (node (node (node (lf 110510650499207) (lf 918841536971112478) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464460) (lf 1044943975603830854) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852433461)) (node (node (lf 114910844559497) (lf 1135023665269669972) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 1144013269855240244) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 9002983966861419020308) (lf 1777753) (lf 1777753)) (lf 8523849825)) (node (node (lf 1253401) (lf 100065222721590) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 1130500272620437512) (lf 106115288703129) (lf 106115288703129)) (node (lf 1135028616360984732) (lf 127557308317776) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3440943)) (node (node (lf 35736342732825) (lf 954846691403137048) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543137) (lf 96767425511456) (lf 4362543137) (lf 4362543137)) (lf 16577781927) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 89620667826204) (lf 90119) (lf 90119)) (node (lf 319523) (lf 9371909843336049639448) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 114359611818016) (lf 106115624304824) (lf 106115624304824)) (lf 128108541542600)) (node (node (lf 13490004101) (lf 1134996726899245086) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1144001175227334686) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 1107994370387132486) (lf 14966988943) (lf 14966988943)) (lf 139104664461493)) (node (node (lf 936845489248239752) (lf 138549404860512) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638464533) (lf 9371900852629469298742) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1062931982679539734) (lf 53332287348761) (lf 53332287348761)) (lf 8523751521)) (node (node (lf 31337759301641) (lf 918844284810657864) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 936833943771676680) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 9002983999846767853648) (lf 8523604055) (lf 8523604055)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 13087408240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 810733701276532764) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 1130504672680280102) (lf 14430036103) (lf 14430036103)) (lf 139104127639725)) (node (node (lf 95117487743115) (lf 810743601377476654) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 954857685445673004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 6124994647185017716744) (lf 14027432137) (lf 14027432137)) (lf 140204310323383)) (node (node (lf 117108257235091) (lf 954846693550620696) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 963875879816708160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 977398781112287384) (lf 1071947978161569824) (lf 977398781112287384) (lf 977398781112287384)) (lf 3219847)) (node (node (lf 101715094462601) (lf 139647641436256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 972862741059141644) (lf 1548349) (lf 1548349)) (lf 1925349) (lf 3375425))) (node (node (node (lf 1543577607) (lf 107212585041944) (lf 1543577607) (lf 1543577607)) (node (lf 12416589991) (lf 85769423945756) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125705) (lf 936845489918836784) (lf 119310502125705) (lf 119310502125705)) (lf 17114718439)) (node (node (lf 7527046280383705464964) (lf 107214464221236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 864786792409727022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771155) (lf 9002749775282748817420) (lf 134704738771155) (lf 134704738771155)) (lf 729145)) (node (node (lf 7822230220957885309060) (lf 774706006990356510) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 112157703012428) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1044953867785797664) (lf 2056413) (lf 2056413)) (lf 3408153)) (node (node (lf 85837127537679366701088780) (lf 7895981166252251250712) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091061) (lf 1107970730014720014) (lf 16980091061) (lf 16980091061)) (lf 7047258149) (lf 3539285))) (node (node (node (lf 13355901063) (lf 89620667564060) (lf 13355901063) (lf 13355901063)) (node (lf 828759099600830600) (lf 864777996316704798) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 100344827939109294114947084) (lf 16846094424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454063665)) (node (node (lf 10671480967) (lf 1135014321366990912) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783057) (lf 864790092018352180) (lf 106114751783057) (lf 106114751783057)) (node (lf 103367511432038389123694614) (lf 972858889278324756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 118209782161559) (lf 900815592649981998) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 138546787516512) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 9003074054247129382960) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 855771350710796430) (lf 864774697781821464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 10403102742) (lf 12953575583) (lf 12953575583)) (lf 7986798663) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 94568939913260) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1134990677303492632) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 130852286480416) (lf 1597507) (lf 1597507)) (lf 15906726059)) (node (node (lf 13490135177) (lf 878297596391964716) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307651620) (lf 810742498443296812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065159878) (lf 1044953871208480856) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1135041812513980596)) (node (node (lf 14161191059) (lf 138549404860528) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 100063075106870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288981) (lf 9002803823975835500566) (lf 6510288981) (lf 6510288981)) (lf 1024097)) (node (node (lf 31337759285257) (lf 1135017066924834888) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 1130534357481406472) (lf 1548443) (lf 1548443)) (lf 17114587351) (lf 3424565))) (node (node (node (lf 2483101701) (lf 734172511369134104) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 7527136358968959959068) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 1130512369261789222) (lf 57729796874311) (lf 57729796874311)) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 918841538044854318) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060943) (lf 94565516967980) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912656949392) (lf 9002749773083725561864) (lf 114912656949392) (lf 114912656949392)) (lf 1144050111280365750)) (node (node (lf 117108525703317) (lf 1143997877900525592) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 1144019866924875840) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1062946276330831904) (lf 761939) (lf 761939)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 7084252369413516525592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 698140415144149006) (lf 4094074925) (lf 4094074925)) (lf 1925351) (lf 3162439))) (node (node (node (lf 4764852231) (lf 1144003925751349272) (lf 4764852231) (lf 4764852231)) (node (lf 15637880999) (lf 1144000075715706908) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906121) (lf 1130538758212337712) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946281)) (node (node (lf 1171471) (lf 963877534855512118) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 918829989012013102) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 8560262104693537964044) (lf 134704738771093) (lf 134704738771093)) (lf 2089211)) (node (node (lf 47832447000599) (lf 86871083057182) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9372081008709192351820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 9002803831672416895012) (lf 2056415) (lf 2056415)) (lf 3440925)) (node (node (lf 846763051944411276) (lf 783709904489005080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 16845537300) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 3490135))) (node (node (node (lf 1188963496369373188) (lf 774708756708950046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936280432230536) (lf 900806793335734302) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 121510062301325) (lf 15973179502) (lf 121510062301325) (lf 121510062301325)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 1135017070347386952) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460881) (lf 954862084565925940) (lf 12953460881) (lf 12953460881)) (node (lf 135804116164759) (lf 9002749779680795328532) (lf 135804116164759) (lf 135804116164759)) (lf 1148555360443678942)) (node (node (lf 118208171532423) (lf 864790094165835828) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 96767426125872) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 118759604551736) (lf 8389369885) (lf 8389369885)) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 900803494800850968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 972862741730230294) (lf 17114325175) (lf 17114325175)) (lf 16577798375) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 100066498052150) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 7526983236581629083676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (lf 1941613)) (node (node (lf 11476770955) (lf 900814494413422636) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 9297978762848117375020) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065127054) (lf 1108013062084804712) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2023543)) (node (node (lf 1220629) (lf 1144052854756982908) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1144014369366868022) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 135249997512726) (lf 6510288969) (lf 6510288969)) (lf 8389402689)) (node (node (lf 48930482233353) (lf 1135019265948090444) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564827) (lf 85221546655756) (lf 1564827) (lf 1564827)) (lf 17114587295) (lf 3424567))) (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 900805693824106524) (lf 15503515783) (lf 15503515783)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (lf 1067481769849749676)) (node (node (lf 112710479126669) (lf 107214061568046) (lf 112710479126669) (lf 112710479126669)) (node (lf 91276186993368266130636814) (lf 810743596881182766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 108860778528776) (lf 16309199059) (lf 16309199059)) (lf 9372058511608756486326)) (node (node (lf 99516339626117) (lf 819740903752515612) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 918844282663174216) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 12348489760) (lf 1007711) (lf 1007711)) (lf 3195149)) (node (node (lf 253979) (lf 702645111196188696) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 10403037198) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3342663))) (node (node (node (lf 9597689991) (lf 878296495806578716) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 783713203023888414) (lf 15637815461) (lf 15637815461)) (node (lf 1044953874766045320) (lf 936849887965347896) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 62129856913489)) (node (node (lf 87420906365067) (lf 1144021519950659638) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333678124) (lf 1135002771931267118) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098997070630109332) (lf 9002686725987477143566) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8389566573)) (node (node (lf 84023517546404981246148614) (lf 810742500590780460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1144030862041153620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9002803832771928522790) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 810731502253277208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1098963531162615828) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 3514795))) (node (node (node (lf 1188989885655097348) (lf 819744752982736926) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11745468587) (lf 954849989938020382) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 16846340214) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007157)) (node (node (lf 114908697059465) (lf 116559172075604) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 1135006070466150452) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 118757188632596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9408965512754617893054)) (node (node (lf 7896026205551489900690) (lf 1144013271063314484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 747682759421771784) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 118760544075846) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 35736342749209) (lf 918817893310365720) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 1130538756467507222) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 112163273441356) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 9371657643955939688476) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 1062939682415673380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68726792233005)) (node (node (lf 42334217674763) (lf 94568939651116) (lf 42334217674763) (lf 42334217674763)) (node (lf 6936768500368374268044) (lf 900814490990870572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 666607513789169672) (lf 62127843418185) (lf 62127843418185)) (lf 69826975031351)) (node (node (lf 46732801155093) (lf 774702708455473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 918839883542921280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 1062939679260966944) (lf 119311441764505) (lf 119311441764505)) (lf 7584096321)) (node (node (lf 84628054252200188107194376) (lf 117657408634966) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2056371) (lf 828747552983023628) (lf 2056371) (lf 2056371)) (lf 106389051217826615441096736) (lf 3440955))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 9371864809538799108124) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745161) (lf 1130504673351368752) (lf 57730333745161) (lf 57730333745161)) (lf 69826572574767)) (node (node (lf 112711552835717) (lf 954862087988478004) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 819750797209681966) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 666609712812425228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852597337)) (node (node (lf 6641530511650192507012) (lf 85771571429404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1144024264971518024) (lf 101717107957911) (lf 101717107957911)) (node (lf 679963) (lf 15570108448) (lf 679963) (lf 679963)) (lf 3244303)) (node (node (lf 1269899) (lf 7526983234382605828120) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1044920335231418382) (lf 12953559197) (lf 12953559197)) (lf 1990819) (lf 3244369))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 12416589961) (lf 819742000042917918) (lf 12416589961) (lf 12416589961)) (node (lf 1925323) (lf 13288824902) (lf 1925323) (lf 1925323)) (lf 62129722695729)) (node (node (lf 96217938927759) (lf 107215269396544) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783085) (lf 7084369478396991160372) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 738671705165398036) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 100615985504407) (lf 94567664451628) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 1144031961552781398) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 108863462883376) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 86441664234464075638292494) (lf 819738702581776408) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341871) (lf 792718756635082774) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3342697))) (node (node (node (lf 10268778631) (lf 954870333990141982) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 86868935573534) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298815628) (lf 1130531063107223622) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 68727329169461)) (node (node (lf 792713258540826760) (lf 1144030864524427348) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 864791190456238134) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 9003056024455457079316) (lf 53332287348821) (lf 53332287348821)) (lf 8523849793)) (node (node (lf 18143619768341) (lf 900825488254632000) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 828747552714588168) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 127557845188696) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 53328528777241) (lf 9371900836136794882072) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 101165472088096) (lf 4362477601) (lf 4362477601)) (lf 15503777959) (lf 3408255))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212853870620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 83570400690200) (lf 1351843) (lf 1351843)) (node (lf 106115624304816) (lf 118757658394656) (lf 106115624304816) (lf 106115624304816)) (lf 7449976939)) (node (node (lf 10268844169) (lf 1135014319085289502) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416805) (lf 783720899605282860) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730767) (lf 1130538759688732742) (lf 16040730767) (lf 16040730767)) (lf 139104664330421)) (node (node (lf 1543675923) (lf 138551552344160) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 963870382258569270) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 1107967979624333334) (lf 5973401673) (lf 5973401673)) (lf 8523751489)) (node (node (lf 18143619751945) (lf 963880281084444744) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 972862740790706184) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 8707908156658962727000) (lf 6376054815) (lf 6376054815)) (lf 3309873))) (node (node (node (lf 1089541) (lf 138549405024380) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 819740901605031964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 11141341222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307900154029)) (node (node (lf 112709673787531) (lf 819750800632234030) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 954857686519414828) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7305586267904576503816) (lf 14027432081) (lf 14027432081)) (lf 140204310192311)) (node (node (lf 99516339626131) (lf 83572548173848) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 963875880890449984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647448) (lf 828759092217905184) (lf 119311374647448) (lf 119311374647448)) (lf 3449251)) (node (node (lf 101715094446217) (lf 138548129792112) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 1044920335097200652) (lf 4362575925) (lf 4362575925)) (lf 1990885) (lf 3408193))) (node (node (node (lf 2617319431) (lf 89620399128600) (lf 2617319431) (lf 2617319431)) (node (lf 11879637129) (lf 1134992876326617116) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147913) (lf 972874286937866288) (lf 128106595147913) (lf 128106595147913)) (lf 140203773452463)) (node (node (lf 7527046286980976582794) (lf 1135006073083625524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651726) (lf 864786793483468846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 9002803818478277361676) (lf 119311307530389) (lf 119311307530389)) (lf 1024123)) (node (node (lf 1237015) (lf 783713206245113886) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1144026463994642508) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 1062968266563715104) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 774702705234247704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 738675560972320788) (lf 12684992669) (lf 12684992669)) (lf 7315693605) (lf 3359063))) (node (node (node (lf 13356032135) (lf 107212853608476) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230564) (lf 864777997390446622) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124504285601153036) (lf 15570526312) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7583965233)) (node (node (lf 11745222791) (lf 1144021520621748288) (lf 11745222791) (lf 11745222791)) (node (lf 12953460909) (lf 9298023803242437673012) (lf 12953460909) (lf 12953460909)) (node (lf 135804250415303) (lf 1044916484389994516) (lf 135804250415303) (lf 135804250415303)) (lf 8523800687)) (node (node (lf 100615985488019) (lf 963865987433283630) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 139646433362016) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 9076897059339120836656) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 999886538786652302) (lf 864774698855563288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 16845553686) (lf 17114341567) (lf 17114341567)) (lf 7986798631) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 95668451541038) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1143997876692451352) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 134150821412896) (lf 581699) (lf 581699)) (lf 16040943819)) (node (node (lf 7379382255801213173892) (lf 810742501865848876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 9297969755648862617644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999913480043151502) (lf 1130531064315183192) (lf 999913480043151502) (lf 999913480043151502)) (lf 1135041812513849524)) (node (node (lf 12013723795) (lf 138551552344176) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1135007169977778230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 9076590800270807924758) (lf 53332287332377) (lf 53332287332377)) (lf 1024065)) (node (node (lf 48929945329673) (lf 1144024266179592264) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056381) (lf 1130538755527983112) (lf 2056381) (lf 2056381)) (lf 14967038111) (lf 3506485))) (node (node (node (lf 1409392645) (lf 878287699444989976) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 864776896805077020) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 936839992360697894) (lf 44535120453641) (lf 44535120453641)) (lf 139104127393965)) (node (node (lf 95117487743109) (lf 95668451147822) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 1144008871808598060) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (lf 1144050111280234678)) (node (node (lf 99516071190661) (lf 711654512695427100) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 1135012667536048192) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 1071953475719790624) (lf 761931) (lf 761931)) (lf 3227913)) (node (node (lf 972878684850651272) (lf 7379400274593406222360) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074909) (lf 85221680873486) (lf 4094074909) (lf 4094074909)) (lf 1990887) (lf 3211591))) (node (node (node (lf 2617434119) (lf 734173611149213724) (lf 2617434119) (lf 2617434119)) (node (lf 15637733513) (lf 774706003769131038) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874766045382) (lf 12349300792) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7584211053)) (node (node (lf 9961448981879698046982) (lf 100066497658934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 954858784957300782) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854716114) (lf 9003074034455920082956) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2056435)) (node (node (lf 30238650327059) (lf 86871083188254) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 963886874932985940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 114360215797796) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 990878240020267148) (lf 783709905562746904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 936833944576983060) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3318163))) (node (node (node (lf 1188989884648439812) (lf 878296495940796446) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432214152) (lf 900806794409476126) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 130306155323533) (lf 16375832692) (lf 130306155323533) (lf 130306155323533)) (lf 16577880275)) (node (node (lf 97316511015053) (lf 1144024269602144328) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912544912) (lf 963869282746941492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 9002758786880050085908) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1148555360443678910)) (node (node (lf 118209782210711) (lf 98965710962740) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 1269883) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 127555697705016) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 18144022470681) (lf 900803495874592792) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 1044920335768289302) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 105564056191040) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 711654509474201628) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (lf 68727060930637)) (node (node (lf 11476787339) (lf 918828892922937388) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 9371765739143089799212) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 1130538761970434152) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8523800663)) (node (node (lf 29139004465171) (lf 1144052856904466556) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 900825485033406528) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288921) (lf 8560262110191096102934) (lf 6510288921) (lf 6510288921)) (lf 925793)) (node (node (lf 48932092911641) (lf 1144026465202847820) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056383) (lf 738675560435449868) (lf 2056383) (lf 2056383)) (lf 6510288977) (lf 3506487))) (node (node (node (lf 10000343173) (lf 783715955561054232) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 900805694897848348) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (lf 1135037413930401964)) (node (node (lf 112711552868493) (lf 1135002774548742190) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 810743597954924590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 118756383326216) (lf 14295916691) (lf 14295916691)) (lf 974905)) (node (node (lf 117108525670533) (lf 864776900026302492) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 109958679756872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 972878680487821344) (lf 778267) (lf 778267)) (lf 3244301)) (node (node (lf 1286299) (lf 702645112269930520) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 891797947900542990) (lf 8389107741) (lf 8389107741)) (lf 1925315) (lf 3391821))) (node (node (node (lf 10134560903) (lf 783715955829489692) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 783713204097630238) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 1071957876786708536) (lf 1663051) (lf 1663051)) (lf 62129856913457)) (node (node (lf 9731956875) (lf 918841539252813888) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660497452) (lf 1144009971320225838) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1098999269653364884) (lf 792711602964267022) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852565098911132447113276)) (node (node (lf 87421443301523) (lf 864785696119324716) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 1135023662652325972) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 118758396592166) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 1302559) (lf 810731503327019032) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 85222217744406) (lf 4228309023) (lf 4228309023)) (lf 1892455) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 878307491057238046) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 963857188119035934) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697804) (lf 936857584546742342) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389566549)) (node (node (lf 114908697043081) (lf 116561319559252) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 1144013269855109172) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 134150351650836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040509)) (node (node (lf 7896026202252887867526) (lf 900819990696493110) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1130494775062216712) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 127556637229126) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 53328528793625) (lf 918817894384107544) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953509409) (lf 90170355646496) (lf 35737953509409) (lf 35737953509409)) (lf 16040911015) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 10939924576) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 7527046286976412385308) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 1071946881670430756) (lf 14430052551) (lf 14430052551)) (lf 110016824881924623630630956)) (node (node (lf 42334217805837) (lf 107213927350316) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 7822338316140471222316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 6789068426640514777096) (lf 62128917192781) (lf 62128917192781)) (lf 140204310421719)) (node (node (lf 46732801187861) (lf 783709907710230552) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 918839884616663104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441666201) (lf 1098968476816801824) (lf 119311441666201) (lf 119311441666201)) (lf 3162371)) (node (node (lf 84122774184073) (lf 117657408766038) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 10403020812) (lf 1400987) (lf 1400987)) (lf 843877) (lf 3473723))) (node (node (node (lf 11074183301) (lf 954852741401444376) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 954848889352650780) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013063) (lf 11812429872) (lf 119311039013063) (lf 119311039013063)) (lf 13503521126143666995246)) (node (node (lf 112711552966797) (lf 98966986031156) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 9297978763947629002798) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200349672429731860) (lf 9002677717688710758412) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 7852597305)) (node (node (lf 7822122132367603810436) (lf 85771571560476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 954875278705459276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 16509747232) (lf 1827037) (lf 1827037)) (lf 3162391)) (node (node (lf 1286173) (lf 711652310450946072) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 1071941932995690510) (lf 16980123837) (lf 16980123837)) (lf 8929278100447367282850) (lf 3391829))) (node (node (node (lf 11208351879) (lf 954852741669879836) (lf 11208351879) (lf 11208351879)) (node (lf 15637881009) (lf 819742001116659742) (lf 15637881009) (lf 15637881009)) (node (lf 1679437) (lf 16845946950) (lf 1679437) (lf 1679437)) (lf 7584194609)) (node (node (lf 10671497359) (lf 105564055928896) (lf 10671497359) (lf 10671497359)) (node (lf 97318524526737) (lf 819754094670823476) (lf 97318524526737) (lf 97318524526737)) (node (lf 65426780905495) (lf 747678904554356756) (lf 65426780905495) (lf 65426780905495)) (lf 1139548161054572732)) (node (node (lf 118208171548823) (lf 94567664582700) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 1135024762163953750) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 118759067680816) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 7379562404179991855128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 792716006044074006) (lf 8523341855) (lf 8523341855)) (lf 7047274535) (lf 3244397))) (node (node (node (lf 13490004103) (lf 89620801650718) (lf 13490004103) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 1134993975838244894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730823) (lf 1071965573368102982) (lf 16040730823) (lf 16040730823)) (lf 139104664576213)) (node (node (lf 936828446616682632) (lf 117660831187030) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 864791191529979958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 792716001010778134) (lf 5973401685) (lf 5973401685)) (lf 1040497)) (node (node (lf 13745439023113) (lf 105562780729408) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 10402988040) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 129756868477016) (lf 6510338135) (lf 6510338135)) (lf 3506479)) (node (node (lf 53330676293661) (lf 963853889584152600) (lf 53330676293661) (lf 53330676293661)) (node (lf 96716463925156082222497824) (lf 101163324604448) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9076870068535266164902) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p21242 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184e36886128dbf1b2c36f46dd8d961b7236dc6cb0db5109e208842685ff083417f44bd882a12f20f3c1b903cd07b60dc81ec83cb06e40f246e38d961b8a73dc5911cf537b61f68dec81971b340654dc580ce3712741c39907260d32740c4b309dd0a9606a802485430a841c582a49cff024406947a38a7e150c247476d8f461db2737c45908f11f5e3eb86028f5f1c8c3d746398aee18e23dfc7f10f7d36ae6d583fe845708141154349840a177c737423b80c608241a4823a80e300ac0c7807089ef081427b47dd8bbe394a399c7330fba180a73ec7dd0e6539ee3248de69cf319743014dc780ca371a263c4c70ab1152e2f78604892b173430244918922152c24a473b8fd61cea310c6d50c410b6610282d88fc71db43d187e28ecb1d943f5872b00d939de21486048f331fec3cc83849ceb0f9c2034e53840a394a739c5cb00e939c61958e5689b3391406944d589aa150426c47b187760a7239ec0d30e7a1ec216cc22905b21e063c087648e7f1fac39f4e6f865608aa736c4590925387e1028e1e9cd719c41d14e6989b61aba6e3c5ef0822110c6e34e678b6216cc0124e519ca21eca3d6c4eb02ed060e0c187ac9bbf10442f684431bbd18fe2f0863e9ccb178420c4e079c0e01ca731c59f1c15387e2f38e1e80eb182431a407380e6000403a4e618bde397e2218dd98b9618120d0c1a11bb139762f48e0a9cb71d2c3ab4e5984fa0e8a72bc2050bd208aa72ac3f905b138461028185065638440394e53855208a2193c3f30b2a07a20c1c7eb0e5601c20a9c20503060cac0a98327045539463e7876a9c9f16d432547d79bfe1f5a27bc2ab045113d627a854909ed393628e84b309e5392e0228155000601c23a0c3350e811cc62f284df08350d4e3e7873086a30d441c883529c9300d407686b29be7080c6f94741840a1d02723c205055208a40678e458ece1cf63f3873c9b8f13a42134d9f801a00240b847e1801205ca3a0c5df009e08aa193c76906471f843a0413b843a04ec1938389064533961f88dc682f305d4671818f1a6d05d60c6819919c900560bc801502e91a4e22c848e8d1f1a4c2d3868e8c73006c0558d9e8c6f18e42d286368eeb1f943ba4e4384e60ae2720c0e3004938fe31d848c9c7b16f40124e3b821205ca71cc5a30b4a192a3eec7a30fb938de1f284048427080c018828b042538d604980ea9c67162c2ac46b381260312357c6af0b5e1aca718c3e5080d04460dc81110ab104a60948e269c5f082411dc5fb047527a64f4871113cd38b61c583931c570b9c20347a1870a1eac3d04e2986761ffc3cac7e90f29389e2b98d8e81d30fbc07441d3836e074a712c1bd036e030a711c4b50ce509de10582770049382e0248e0a9c431d441bf813c9c3f0cb411547218e561c843d684189c3b005c2df4e1b8bd2106620784189c33103c029841a9c2f0bd41d14e15871a0e7c14e4e13841217dc2df4e118456383e6cc872a9c1b01bc3afc75f0fda1cb23c2c7e70f091e063f587809c17103c20c8e0980de381e3d687eb0e55381613a82c09c07015424747c18fd21f02700c64901d6123a6ffc7eb0f5937f62a3855708e937ee1018212942728ac50981f5135d37e602a805b091d37de2f586048cd71b3c3354df588b211d2335c66b0ab137ce18285c5006608526f8c6870dbd37be084813e819716541f986f2818f031c00580ca82bb0fac0ae4ded8d9a163435386f08a5f06d41eb814903bd11a6341867f0b7d07a60dc81e888c7118c29784689bd71b341f386f29bd31384392c7270eb11c4e38586f716cd1c1e503870b14111bf637e8b2d16521be459546fd8e0e2d9c37e8b648e0f1c1c3898b688dc315d4370440b88ba1b442c886410de60e4c30941458d961b7c37086690ba216fa0a0c141001a0512204c40b070e1022391c0070e4a1c8a3a3c7e90e8d379e1f886f49bcb17141094dd38822374a6f1c3ed0ddd378626685269bbf139c2134ddd85fa0e8a6edc2f50699376608481768deb1b3437a4dd78ade15625e0cbc1177e15626eac7ed0ebd374e274843f084d374608583a28287042401f831b028502660de80989b9f08640124755890211fc1634137826e1d526e6c5d30c69372e104823a9b93043c0b841378ff61f42098c13702520092092c12502620092096c573025907ae2b784d081d3164c0dc80e903d536f60db8dbc9b8f1b342c886490de5371610485fd0475370e1de84068e6f1f9c39b4dc1877e101a3efc7e70fbd36fe36586e08f8f1fec3e347cd8e961f4a3b8c7f10ee11f2e3ea87cc8e4f1c9c3e54db9836e36e26dec577077a074a05fc577017d36ee3c687e90e9936e62bc8db88ddf1b343774db98796074a6dbc2e11b651fce3c687e90fe536d6393879506751fd60e887f49b670dfc200472986f61ca26d8c0bb03a536be105820d074536b613a82a29b571e9c3a5c7f10e95044608881e88f171fc43c54da9882610542ac4da789fe12c42604da5896213826d1c1b30ada071a6d0c3c30256363a6cfc1d3039e0f0c0a14d9d85e60cea0aec1b902ba07a26cdc75d1b331fac3b2477d8fca1df23bcc7fb0ef1365e08480249b2b06e40f54d938f4a36463fd87548eb71f543ad47f98ff61fe23a8c3790e530ee420040bf836e02fc1e381d283a31ca43a8412d836e04b40e84d8f836e07426c6c08d035d) (ReplayFast.packedGroup 6 0x3c661f886f29e2f04ac4c4498f816a36e24c4c3cb1b1d248e4918989131d3c561f38eca9e171e443c44ef9841e0a324c7cd09131526264918a6d1e163be44c483bd06fe27b4382898e9b6f0f8c6db4f13877e36fa785cd0912453b2e1dc837b0809393e16782730c36027c1474b3982ca0d3a4f7c6750dbd27b61f384048e530f8c39449af8ba23b2c31a4923935e248c53689ef13da07dc59c45af8b5e393a59cc6ff13123c243858b39077a15e436f8dbf12963c2a4f6c71713d926be4d78a6c9e230ee42024f0f87723b724f7ca6d166e07dc4f74f0d8f321dbc1464f0b967628d62c88dea935f28d44d781f313d928d60f781f714691dfe3ad877e9c4f0ef47134f09816a36f2537c2e1080d29b65378a6c8a7b0c3c3c4878f0f321eec29e84c09e0f18547824a6f8e2e29ba394c2e50e513c1613982cf051d15a630e85690dad3c0e1e58dbe9e0311642394a71879604b23b9c30f0f1a1dca530c4b109fe13824a5c5d100e9248e4a589230e3229ba4a5c92314e2248c53083e70776252c77fc2eb080d3bf61b9840094e329c437f8a6e9df70b9c2044b1b86f610224c6c0af131928ae13a82df01c219241f882c6942717c4302498d814a0092491c923142607c40fc898c9427248c5158a13162e25f465385790e1a2c6a77bc3d70b0e054434d81e31ddf0cec773c7950eb128ae1e38a12931b263450947c58ea61f12509cee7145607e451a498d942636e43878b389247263449182eb13bf0dfc204498d9dde3be44c783e71dee0eec203898d166e1c2c59c498d93be1c444c64ef787ce0eec77b84069df326240f989389def36e42bc82971b7d3bd610b831e9ddf1bfc7774ef387760b7476d4ef1896613c2777c701166d3bb60598db8942728d4059898893bf0bac4c549bb82660c82491c9bb13be0bac49149df93760eec4f78e750dfe27c24ddc17b03ea07bc0fb89bb13be284c58b4ee987c2101a509cee914253bae34c833a9dd328d459b8ca70af21be459c4a1385d639d459d49df83ea25f4173817b137607d44be898b1cea1bfc4c749bb87760f1c50989df03f607c44dd49df93be07bc5304ee783e607c458b4ee5877e3b72771c66b0d213b8608c81c68fe71fcc1874edf8272363a76ec2e51db70f8c20344c5898a156276cc14d0675362e1d68565013e345e08f81ca9a130dfc176840899b719dc6c54caf99b635140ec8d16994f02cc0e9437587c20dd42024ca59a12329c02980511949329e6848caf009e329a684c045008e01246844d9780ba365a76bc5e9045138367068e9c9dab3ae41d14ed380be0a92768c02d1c1a3afa3cdc5df008e391411582f307aa1df615c877d0f353b3e2ef85c50cca180a743c4db06523a1a766c789061d3b2e2da86908563171401685df00861cb43958dd51b32080c10a87cf1c8a08ac17983ad055e0ac4764c7990ede0a3a108c305042117262e4830b00da3b1e3af82149d8b163c6ca4ec38cda0bfa760c4351c153afe2e28e9c9d7b177421a802d1d7717147584eb98c2209fa75bc5b50b4a1a4275ac5c50bb2195c7198e9c9d6700a4021806e9d631ccc0374eaf8fb63ab61a980729d1717647454eab850a0b5a27bc5e309ed3aa62f187309cab196472a4ea78bc23a960148e0a88b7116c30941838086060c7324ea3885a37c2750c3e10ea11f5e3eb84189d3f012c0694e9d80620a146fd4e9b89b61072069c09101a5044e0ad81129c6737543ec8602930f12cc71942d980960aa42ef82d889bb13744c34e99930e248c0a5894a9c77164c0f444cb82560f0c2bb8d8e88fb04ac1e1846d1b1d11de23b854308f90a9615f85f71b95042608482a51c75131e26584c69d2f0a5430680948e7b013473282ad0e793a5617a831c9d270bf47114e9184fa16fa747c54f0aae123a04ac09504fd1fa61f287e89d1b0fb41d1433d867a05da1a4c04f06913a2e20c86550fad3a2619486b09d0f08ac728841a81a70aa40694e85877a363a73cc3e503c925de4bb8151130d39c617b8112892b17ac24a41ed8b2a07b260bcc15182e1562723c59303cd1f7602587dc9c8b177c1144df1809a1ed23b6c76d1c3537962a48551091d36c6051802481a7034c72282288f6b386c2f482a90edb1ed43b682288ff7164c1f98d948fe327944df81f113691fb64db81ff13cd1fae0b9817707d61fa62c98d948fcf17f421341538bbe054a3f2c04b1c8d1f562e08e788f9f010c3ee4731808e394a207c40f0e611f0e0298e708407080c6f24175832605d23dec6cb1be1071e0d981c683b706d40ed41e1836a07823d5c5771b611b5e36386d68423080c1084215840608520e4c1b30391072e0d981ca838b06cc0e241e3836a078a0efc1b503bd07760da81dc844f0814113441b881e106a114c20504511ba636486e8883b103c20e47538f561d4a3ddc7d50f851ee63ea87ba8f671f3c3d947398f9e1ce23dbc7e50f711e363f4878c8e3f1fc438f479f8fe21eda3c8c7fb0f211e763f387bc8e6b1fb439a40078fd6001a1c2c79d07091e6e3cf83848e3f1e6c1c240078e3e001a732c04d1cc9395e0298e569c471b3c71142138b8e084a70dc0531c351b8636586e09ba701946e941138376044a339c6cf0ce509fe105827e8ddb1b3437646f18d9a1bc2379c6cd0de507360db81cc839f06dc0e741d5836e0752111c2070445)) (q (ReplayFast.packedGroup 6 0x30dc0aa83291b951f7e01480731d6601bc0bd8bbb008a18845d647d788f211845bf833f90de2e7a152c479187e2dfc1528657067e2e5c5d5802d08fe3d145d042a588f230fc5bf86c10fae2a8415287df151a30623efc38d073e0a740db847f087e1f7c51b8a9d013e129c59a47d7974a2e5c2e2802d112e2e842ee80490fad225e23f8bab0bb2180c73e889688f32e7c5bf8a9f0aae151c0de81bb067e11d400285d3040e10440128a1f0c1211e250fc6c118c630fc5bf833f18c219940de81bb040e1044012803f0aae151c23a8005036e2f2c6368a8b0bb2180c2e18c6f12fa287c2e9821d043218d42da85ad0d22148428e8426943f27dc4db8219013e27224bec17b02fe287a19fcc3f16fe1b0443782a5182625f454642a58c02155c2a785470aaa305c7688eb5008e010c0228c7f18562edc5f482a5067e09ba551cc5d154321546094a9f80522a3e7a28c5c951b3b4475a80431922122c5dd4a8b80521f6c1a98073042605ec50fc62117c925f675f8ed11d6a1d8c021804506a601cc0bd862117e2122c5d6489780e601bc0bd80450c422e4a437c0291e8921560248ebc8fbf120421f8c3f073e0e341ca839b058e25945e085fd1b961f9c6e984e7069e08fc1b9829d12fa0b344ac47838aae153c246473d81221cf239bc04908351cce3048e128cc306dc0dc882f106607c441e4621837606e427481728c3f06ec0de85bb1c79170614e85570a8e125623a863488f706ec0de8e6688f3086431a43078b9611243024005987e00146354213808a05fc03640a181220282002c38d073e0a8c42a800516fe2e7c14481b7006e2f2c60081c1010224c2002cb9f042621540138005060e118423c847b090e2ef223dc0490cba170421a85dd1d6111e6633865d0b8210d42ee87331d65118623f8c5c861310ec2458c7a860f155c2a38479051201ac1c6839f05463d24082895a800b084c42a80270612171c183800500923834080c42f18c100162ab854708f200142e38e9d0ec21f7c144806b071a0e7c151847b0202122c63b8c830cc21184310447b9e92256a183c3090426215423f838d000a171c74e875d1b320a241cf82a318ba31bc0248307049a309c2f48e53090e2ed2183c547071a1b8c107855707360c7c62783070c3e11ec54540058b8e3a743b087370512009c3c180a1000a383421484948f07009c2e685c70bd63d243c186048f0f0fe454d47838852110470685e380923172184c2130bd60a2442a8027071a0e7c15185570a8e15542f18c13007e173c10e825908f60c243c18f49189e309c5e5818d008e01b43958d991c3e31cc33486910c0a11242684783871a151c6df8aa30e1a2a82184c5470aae11ec1c681b70aaa1b8c26b83091516287c5518a9f0cfa047c5ea4309989e31bc5e583090c3f2a3430b8a8e8bc7090c60942138bc60a9c42a861f18da084c5cf46519baa1e0a109c65105120b5c3c18dd504262dfc01c8c128c3f178c1538855004e187c5d48c130b8e37ec3b08785183a0b5a30fc39f072a178c16182c710aa00fc15380270372187c6368651173e0a2416b878706a601b45e5817b02fe06345f28c4f0e6b0cfc6cf461f809200145cf8c6d0ca20a2416b87830e6a028462e84811e91178e2f18c13173e0e341cf82a30bc631b43038ba90ca2171c10987610fbe1e1430f82db0e2a2ab23eac1bd03723d1a3c0c2ad05ad178e63688550ca200fc01c8b9f05122dfc5e587d5184e0aac2f1804705ae1e0411447d5847e090c6278c67031a17644378eaf0fa921be1ca839b085210d421d843d18ba31846318dc50fce17f46e984e7069d21561c6839f054606ec1ca81bd112e3d2c103820f187e009442a8c6b05123d045d58b990586194415588b490ab0e341cf82a31e9606f40dd8207004a16a411181b7072a06e443788551e7e302c3a881f111253cfe1c6839f054630fc44b8f3e9e97225c1c6839f054630fc5d48c6b1e7f06ec0de8f3f004a307444e4f3f913e30763288c6c9753307479f8ba8983b0a141448c1c97832f0415682a9186d2f062ab854f0a8e15545d982ab17813d0e0de81b9094e03aa44bcc3f071a0e7c15183951e8631ac44b82c1173e0a244468899984e0aa45da489798d60e341cf82a30aae151c2438479090e226414488969133121c5d1866111322e5c14388979e92225a44cc487037606f410380251e9223c244bc1bb037a225c44c80249e9331842308b9e9e8f03d40754f43837606f410480251e8631aa7a2c5dd1c153d0e7a082870cbe227a7a0cb9f0512304c1218c670cba227a446c1bb037a223444580249e7f0a1c5cb41dd829607723dec571078a1ef279ec09f03913cee2e884ce9e731b44307c60f0ab13cde105820905813cd62b18ee09e6736e401d89889e6307fc100891882db05a40b6802489eb13d427c84b30a510c6e18d8f2484f709ec1634f2f882611ca796c6810d0a16fa0b7c3eb0b1e05bc0f4415f8b1e057c0f34f2b8b1e057c0f44f1d8176075259bc93703e62522536c4b10a021302491c92314da3c740fc8b36931315e44c44b378e322cda794c5910de13c6e1d482cd1e353c9e2bc83cb0dbd3c0e2bc8f029e4b17541114f178af23c5a791c37704620992790c67509813c7e2c58425092d3c7658b871716310b2632482c585920e4c1624f1b84e60a3a59cc6a71671) (q (ReplayFast.packedGroup 6 0x9401b808101060c7432d8bcb1262247408c89549133319c332881118ba304c2ee8ebf0b8a38ca408c42d18b91e060128411091d1d865cf8c3f02fe02143b085570a9e123412082090aae06ec2a781bd037210440128081092603ac1538c67182631b43c086511d7d1d860bf824f0109199e5d182851a9d196e4088b9e87ef0ff41fc8bfc810b05fc61f839f071a0e540de81b907ee0a7432d8899010a0b0c3c180eb082206ec0db81bd03721254040802510e2215c043883703de287c5ca4495892a2232042c65b187e31841fb80850cce1d82455c5570a9e151c2aa8ba1050a305a44cc65b010a0fdc6308c3f1156199c44c8c3e91571d8444ccc27055631b23b0c5570a9e151c2aa848b1742305c63d8c03050a3afc33287610f0a0ff416d465b987e226432d4895977a0aa4619465b973e0e541cf82c1071a0fdc14e81b70cb6222c42b809f1bfa22aa32dcc3f173e0e541cf82c1010a0e341fb829d02fe06ec0de865b004a204424ac08112a5021624a8417071a0e7c1fb829d18c205fc61f85570a8e2e7c3c1866708ea02142168c66810b06dc44a80850102261449c809f12b122560dd81bd004a2254544828501162032544cc1b0cca022c41148958372248c44a8a1f850a2fda333c005071a0e7c1fb829d0ccd12561c6839f07ee0a7400285570a8e16a42db849490230a1460943f798c205fc61f81bd0376081c01c802507ee2094332825b18cd0fde12b8c01071a06dc1ca81b90802313c1fb887710ba021c0f786608cb7104462e4597840e00e401242d7873e0e540de81b901d6122c16142a5853a18d20d4c4170f0505fe16b82a5170a06a463b80490a9630fc5d1817f18ce155c2a7848d0cb6397461782430b2e353a32dc17f18ce00142148722854b00140bf82d70352319c2e58557073e0e342a7865b08be2dfc2a5848d1ce60a74152824318ba1f7e72e8c268cb7196c5bf47238b9637da32dc00502fe0b5c0d48c670b96196c214842f0e4637dc63f47238aae153c71f465b973e05fc16b81a918ce00142ab839f071a151c32d820f053a11d462e8e731d4e31b232dc2d702fe06a463380050aae0e7c1c6854f0a8e155432d829d182e3a9c60f86679bfa39ca32dc029187e05fc0d48c670cb6090c615804700de1cbc3ce84a38cce128a32dc029009238240bf8c670486386c61345c18e5a01ba2cbce631c1906a60bf8c6703520b5c002839f071a172c2cb8609048617022cbc1a9049a06a42cb82d7187e0e341ca840316fe0e542a786f30aae124c2fe8c6d0cb2377c3ef8dcb01c2313c63983f90dce260a32ccc63087231822cbcc3f05ae1c8c40884430aae151c23a838d072a100c2cb8c4f0cb201cc0cc8193180d19660db872f0f0a287c64586590cb5287e333872f0f0a06dc32dc3f914622c7c04f82da8b2f2e8c5d58b9d174a196c1fc859716511c8e40884430e462e1a408c1a910220012459c923180120462e585fd0c091f7e1ca839b1bbe371c1a746c180de383c27b41a988221f7c16b8557073e153c1ca8547037a06e423a81a905861b04249478198c2304c32d8eaa8ecb011c3b284f6835300142e5839f03760e340de86090c6a0a741038dce807f06ec0db803f062a06a409e42d782fe319c408839f0f020e3416b829d11661e1a4b1cb99186e30ac39e8bb29167081c0dd81bd0822373a408c38d073e0b5c14e80050b9620442148219116311ec3024811871a0e7c16b829d0f020e540dc8c01124622cc12182c28a9700a45cf42d78f02001416b84a50b960e7c1ca854b14260b0a2a5c781000a0b5c25285cb1e86152c3c3c5570a9e125a224c4490f0e255c16789808f0f0b34168895e8893254c4b582d312c50b5e0de81bb000a172c31a85b70b72009401387870f0230fc1cf8395102210a42248441116222cc15382c3048609346278a8905ae287a544cc1f182a28de2f08e0a943f01bc0398049033231e216bc72f0f0a0b5c72a8baa85af1cbc3c2828505ae196463648b3837a06e425480ea91632044220854f0f02155c24b4811800a172c31a85ad0c091e1e61f878116e22e2c1cf83950f0e090c161825904862dd41558b7d071a0e54201865907f22b1a3c3cb8b10222dcc142824d16fa0e341ca84030cb21e1a408cb73050a2e2c1cf839516ea0b0c155865915111e06002878110221f7a44bcc5d0866318a437c02d00522e5a408c5cb00ea17ac25286048fbf05fc633478182fe1e0463347d7873e0e54325848705811e062f58c3f000a0e341cf829d0ba606f40dd8207072a181412c82430432009424384a90582209440882d108062062391c6c516f90a962148df718cd05fe0bf82a50e461d565bf843508c11c8e23c817e854b05fc152847988f22dfa360c10501d511e621d8c60854b05fc61f82a516fe10d45cf8c5d18da120432b8c13176a0a1475f86510f010a960bf82a516fd10fe04f8952854b06f40dd8207187e10d45cf8c6d18ba195c2088025090200fc5e5802918da0e7c0db8395058e2ed40488043055a22cc51188b1043a2adc08b81190e461cb4036417f96fe2e7c0148a8f0fae2dfc61f86c108f20a945cf81bd0376081c2088025007e0e7c1ca84810eaa1f7c3958d990e7e318c21f886f177e010c3e78c370bfa1f9c6e984db02fd21be32b8acb055a2ed20bfcbbf17a62fc43e7810702fe) (ReplayFast.packedGroup 6 0x89e0008411000e01ac63580a1804e00b4015814f18262f2c2e9829b04460c541364001800e01ac0dc8001187e0284013802d06361264113431b98d606dc0de806501920a6c60940a1863602847a28c6b036e06f463b846f0a1203c40648bb705020a6c0218c1500de1d7c101431b893201ac0dc822788a622ca050cc6b0c1200f411380a118ba0194609866510a9089e01e80090aae153c2a38555050202bc1138dd504063d1460b42278b8208660de81b90092011c0218c2b176e0afc07540a1807a00ec050872d0bc601ba050cc6b1baa2f2c60985c5042a18d418585d118dd00060038c3f00022a3a032c46f18c1000663581b7037a0004013802b18da195c62e8aa317960a6c18d80c918de11bc2e18e8b18c100a614d80c8800f0014003806500be028410c8029173230ac7538c3680530014032805f0142001c10c80290a96177c002804100de1cac6cc8e45044e0aac7058c40844f177c7058c7e805300140208c49174e30cc64980290d8102860328487000a019402f80070142089c63d8ba7186600a472e4227800e019405080050082089c3b583530a9601ba113c00700ca028419f800700ca02846358609000a017402f8041002e00642ab854f0a8e15546208ba118562fa47688741182e32142e985f3044e16fa050c0a1191210d463b422798f62e846158be918ee00a421d806f0e5636643a08c850d7619a46414065800e019462e41818c12005c00c80d1871a151c034c1450a9e0e543784065800a010403284350bba01a40318ea50bba10d45c88721030101a621a8005008201a40148b9b17221ed45cc40698bba3b02032c005008231245d38bbd00520194037872b1b3201a45f78063186617a4398406998d631245de8ba7000a019439e8c930c120104014806f0e561cec6ff8091044e174c0038017003201ac1c68547028e103c0348c950bee384c21c82a7028a18242ab854f0c9618c424784a50d421a7c253897701a110e60328041005201bc395873b1cfd089e0038005008221bc10c806f0e5a37541138c7b188222ac1018c14844f21bc00382191e8a319a10ccc5d00cb10d4633403f9762399460f4007800a01ac0338269000a0184033806500d609b4003847f187e00fc5da81810e56366461387cf1d52324a01fc54b176a319c01c8c2717ca00fc3e78bcb0ed60d4c109400780d60014033826d00c201940208c3f0432001c5de843b1771001e0358479174e2fbc6198895191200a40488439000e3234395803f04262f4210cc06100ca019c0208219174e2fbc5de8c33112a089a10cc04100ce019403082190aae153c3b1849284332ee45f58ba3185e06040148091055208623b1c01718d618242e980190bea16fc030806500ce0104332876317662eb45c885df005201bc39583531b321f6c3a08603178a170c3348bc28ec7019403381810e5636643ee8c26830301cc75981808ec330bc1548bb88e731294247466792c6308a0c0cb9503022e4a32dc1d917dd16862d086278c4e07c40fc88628c4f21740f988dc8b4306dc0dc859790ee21440ff88808a1311bc71240f381da03cc002449581e6123a152c1bb037a0a92217c0551d1d0fde2ab854f1bf10c262ab854f1bf20012113c0291d66024410cc0070e5505fe0db81bd0182129c064414f837606f410480670049033e0dd81bd0b2d001e102873b1b3208a411380cf0b42053c00340d38876177c75d40a1885e0c22018c1b7037200c40db81b90ec102164a681ef1279020e0c08764807310f463140378a12052c5f64031806224bc0fc893c806307fc0f8894c800b00140bf8085073e0e341ca803700620a7410d82190c4e081c12b847b0c3e16fc2008083180100c601b800502fe02140dd81bd0062081c2e980390446009460083950ea2020e25381b70372201c40581f1103100c601b8b9f180230fc22f817f010a06dc0dc8c130cb600c407a8945126207cc4ae403180620e7c1ca8bb501421ce43b18ebf18ce093c1608c2705521252040c401089100de002817f010a30fc1cf838d036e06e40698039006e0204041829d07ee01d460088590faa199c5d58b91055a247c49981ef128d199e0db81b9111a0a144a28667123922360db8c1f17622f1c15681c1126521666008005071a0e7c0bf80d300720a741fb8075010230fc1ca82c30496100432d81b70372255c4a281f112611d8659b897e8ccf07bc49843f7800a17441c6839f02fe034c01c829d0a8e1b7c31b430598ba319c2188c6281a706ec0de80d3054b16a42d5802481a700140bf839f03760e340de8667004a16dc069825b0549034e5cf81bd0376199c012800502fe021461f838d072a034c03a830504960904201865b07ee224a182c39f036e0e5416187d517822164446809f1159034e5cf81bd0376199c012841102fe021461f8557073e0e342a78395053a09043b08c5d184e17740298305184e121c0698bb48ec310446198c7b0bd2014c3b0848701a62ef23b0c4110aae0e7c2a783950609199e002839f071a081c2dc82a4860b0b0c3ea8496810b05fc0428209113200143b086090aae151c23a8c3f073e06ec1c681bd0496090414e8667060a00942d48634860b353c62a838d073600dc0408bcf063a0c144aa489982fe02141048c3f073e06ec1c681b7073606f45cf824f0496090414e88990822)))) (q (q (ReplayFast.packedGroup 6 0x11a030cc5d184e37c45da4047837a06ec023802518c219944124047837208247478e3500870a9c62e8c2700a602f2020c5570a9e03b424740298ec23112013c001004e11345bf402798d6172c5098c6b0e4600041cf83950586009c014802b00aa2f04020804300f20e7c1c6895304b60a72021c38d072a0a0403c8263010101066358029001200ac3c1803f81ee1422015c00116fd00a60008005005200d45bf402998d6172c45840278aae153c5bc8069000f155c2a78055092d0006635802b0002001c2f88046800f31ac000802b08521c8c003878318d6009c0038c3f00521e1c021805d007d001e003802a807f309c6008c6d01062f92015cc6b0002172c01f802b0bde010201fc03f005700ac62e403f804e000403581bb036e06f40dc8411029e00fc012820718c23004491844318c606542cc884310c221fc13281f106fe236a01fc00118d617bc2e584210c0900ae01f854b007e00b46098c6b0002009c01f80290056012420b8c3f0b9601ac0dd8395037a06e4103829b0446090c12c8bcb184e313c2f48df11c222ed45f2805d18021d440128923032611440d18660805300b40db81bd0a96304c2378028807f01240138c6b007e0184069850901e201bc3958dff176a399463640d38352018601f841718d600042e5854f0c120184318863308de02dc34987df01a306f40dc82bf00be03aa030c027007e31ac0008071009201bc397879d0e5a375420b8061187e172c2ab81b70a9e06f472e8e0b0b3e1794068848f01a6032422f84a318c1034e6358609071a06dc1ca8281053637ec6088c2117ee384c769834108061682068cc6b037205fc25482810536248c6fd8bf680e306dc0de80c30c5e0302032c0191c3901862f586090b7616f430f80d10e4601842548508807f105c6358001000a006400b8065007e18242f5807100be034c06887d700c1034630480d081a731ac000841700ca00fc03885cb0c1218c42438dfc80e300142e585eb0c12155c1cf854f072a01c4160864b091e12940c0863080e3155c2a782431c2a1ce4739403f809201bc3958dff1b3230fc000807101a6382c2cf85e117563834121803e80e3001402f807080cb31ac00087230372248c024806f0e56366461f85cb00ca284c069c4170cce2f0476b4065809201bc3958d99000a017c03240719cba01c2032cc0d09ee2fe2030c5570a9e192c073848e808f172c73b4027804e30fa01cc2a70179009e013800118d600e4023806500c2034c1268c5d022e05540c68c6d03062ed20aac009000a00ec0138a3717a5045e51b8c5681a70024002803900ca034c1c683951802101c01840d38aae153c078848c814307fc0fc89aa80eb07cc4d640618be2225c183806080cb000402385f1007200240028c6b0aae153c03282bf091e0c1c44b8c6b0002011c2f8854f0aae00240028065057e00e42e5848f08de01d405782190502093401e803b004e045c3968dd51796304c1088c4e808f011c6134071946e30da023c039001200046358225008e01c444b80a101a6010c5e081170e56366427b82290bd231fa08bc02700dd04062a783950de5034e00480050c1217ac3eb864900c9028601c8071112e31ac00085cb00d602842288df6817b17a43b6407198d600e4000822500e2009c72e8c5c8143009c023806f0e5636646ff84f71c3631fa038c0090aae153c03083070bd601a6021849680c3040462e4043873e0e541618005037a06e43c180f101d500e60048005000231ac2f780610086397c2f7803d0076009c0078009002231ac2e5803880cb003c00885cb071a151c304864b00d218c405e8632807319640238c6b1796304c631803900e21d942e4872b18da31bc6cc86090b7e19a463985e70e62122c5da406198d600046138e61049a318c3628c4e808717bc2e580418882181201cc18f12fa318a003c001085217bc6ec8c6a800301ac635839f036e0e540038001085230fc6338435087611e401c806518ba01040048027007600f43aa8bcb182631b424082c70b8a195c5da8043055a288c4be806d0eca1cb43958c271baa1cfc2fe87e71b8a08546e984db0652045c0aa8be48083104463581b7037a053c28480c9184e03c4140829b0bbe2ed46098731005a366c101400198ce001c0358c6b0002104405080d30002010420b846118c101060038001082201040a7803b007a30fc636865704250106003800101a601046138227008e01bc61f8bc1062901066358065013606c40db81bd00120104033806101920a6c609806f16de309c1588bb4862b1cac6cc8e45184d089e16b80f118c1034e0008007044e0c5401d803d01a630fc332831b0916084e0dc8c131796171463685d90c061f643ed8dd506a637cc0398213189e05ec39a8be48637199401e803b082231ac6098bcb176a1714021806f0e5a0d4c6ea87db042a180c18585db0bb231bc6398c6d0c1219a42e88e1281a7001c18a803b0012089c00080d300de01cc023804502f62f245ec8621031e30c2069c007062a00f4113809b1826309c02385c50e5a375410a8203075a0d4c3ed872b1b3206c476780d31c8a2db432a827305621e6a18ac227000210440dd81bd029e0c5418d806f0e56366461f8c13184e081c3e7802500c22ed218dc1bb037a01040238025040e304218ac0010822053c035820f04d1) (ReplayFast.packedGroup 6 0x17de2c385010bed1cb66f68b5a80b3099c13780591b950a3e207828e8e470f9c788472187ca3b2a32ac4610ca916661f28d9485730f6c6c8877903c20ae42be85988d831bfc53e46bd8dfe2912359c603146919ce34d84b109fe0544270466f8ea6178a1eec3db07ba2a02230c70308c1199e2ca8da88bb317ac2ec4229845207a2332c69b0cc312c403cc58700f1180e32086028c73159c31c465b93120c64793465982362c8232ac62d165118e608d81c68c5b1bfc59646218d96015406585950be611ea30fc3791df504fe0088023027d184e2c886f30de219040f646038c8a3cb21e0c3c10d0a18ac36e460196221bfc58645f7896201e22f3c58d1e31179617a834a8bc71fdc36b45e183d201746ca45df9a42335c1598d2e8bb703940f2405780ae05c22ecc5ed0de9172620f858b0919170e3858a7c8b8317b435645a7897a15622d0cd471a9219346a2459f8f221d222ccc63b0de515a61b189e48aab1bfc5b4454b801a05da284c5011b4913f60a4833a842715cc10944f78b1214ba274cde509e1139635386f489bb051c0ef44a3882e1392240c3930de911fe22e86410c2508d62c88645046a1bd42f6826a85af0b5c29a81e088f736a40a2444b8e1e112a23cc6951cf50866343821888c31c645b3444d8e322912225c71916c9111e097831c888b107c2484307841a0c1a221c7f500851106368827907450b5e0da8d910ef20b5c3cc40e581ca390221dc21704cd10e66728ac4885f04d478e44279e36103e3ba874e82bb16540ae43f78b221bca1c5c127026a009219fc36b06c2276a19ec56f08e50cc61cc838b073e0ac218dc9ff02a226fa18ac39907160c7a189c9db160e052c52e42f985f219ca184c901120616fa183c2f700490b5e15a833103b507b635281ec857f049c01242b19b5e3a441d142a783a6363c01d86b2854b169c2d186b084a3006c0bb424f8cde16fa126c70b165108a60a3833a844f025c13f42198a42135210ac59507e61bd2109c13903a9084632385be83db1a842df40838ae6020a0eec64308b507261f583a282170f0c08541b182a2161c0ef41ab8c760ada0a9c3c31b1d034e2c5849281a30344069404f809e054a005c00b0c7106a61f28efe80b715fc02d41a387da2ce203ec07d1e45064e0fe8f34831f161c0ee4183875e3b820c0c3c11de905fe087833c8097012c72941558766033a021c3b70085053e0298ed682630efc4f6412d876a15a208bc3c7194d042e2b98ede81e706dc3d540f1877a04b201ac5d3006900c6189803081a71654065805502ba17cc35840d187ca3caa067c56b1e7902f62b58dab1e79020e6c781d3012604c203fc3c502661a1c19040799bd2077a038c393070e0ba414f406f8b0e052c0ef40698b26018606f8d9480b713f46d240558b2a0fcc378404787320e2410b829e808715b40e4404180be38ba01fc57703a500e631786e0806f0fcc0f64035807a0a6c111403182163b0a015c56f08b2261a014c1ef03ee24f2003c25106410006000800716fd009e1bf8264800f001c013805501e5009e6358027000e00ac03c8035073e06ec1ca81bd000a00fc0188411029e00941608029187e318c5da8c01184e166415488ae80530e541cf82c1036e06e40148c05115e21c40f9885680633174631842b18c100ae003803518d6155c0dd854f037a01e4002803f01161e040dc892317f62ebc1ca82091e6e22a41548bf8800f00d463581bb037a00ac002803f000e08240128411049e0102003c02b000a001c21481b9006238d416b80428063001c2148c6b006a00ac002803f037a30fc0dd80310822111c6338c61004a1994411402b80fe001e013854f0aaa00ac002805b00ae13c4003803718822f74623830509b900de013802b000a0e5402c839f00aa0b0401b800700b6153c2aa805709e206e4182803900fa3a6201ccbd905522eb201bc05b0a9e155402b84f1037225944b3894700fa00dc48f400780560014635872300b6001a015c035004e00ac23d805b00b2015401883050bd61e1a018c061187d00ae6358035037a06dc0608e250c5a01a4038803f004e00ac01c861f011e0104208814f04ce0df41bf868d0062303c60486bd180d01060138305187e011c6334039806a31ac01f83f6805700d47128c6b037a06dc060862d0c09009e0138411005600d402d8445029e0a9423d80cf0082181401c40418056009c02d8445082200d40a781bd03760094067800518d600fc23d842709d201042ab854f01da124c3918c09177a196c0374081816e18c2037c1b70372213c043883103fa21fa020c005006a0e7c1ca81b90c0200e407682c1187e2ed46138be518020aa40ec88708073023c0d58266804f00045bf8027007206e401a804100de02044918bfb0106020400285570a9e123c0708046810706e42ab854f037a123c07980ea81032044630406f885e010601a802718d600fc0028081187e015c02c806f18562e846018be90bbe0102040c055176901be02b8059180217745cf8c2717ca010604881d90fc9009e0138c668073009c2ab854f085200ac22580350082312463d806f007230cc24785570a9e03cc068848c807301bc0de81b900a637c45de80f3007203aa037c05900aa30cc6f88bbc806b002401a800480d306dc0de829b0181010618484290aae153c0208c3f1c06)) (q (ReplayFast.packedGroup 6 0x11a436f42298df228220edc1db07ce08a41768dc3051e0d5c204428f845201841768d0903b616441f386f10d2a37ac322864119ca0a3c57988c1117e29644ea8ab5144a07bc1ed852b15be052419b83bf028a15c4575811b0707144c0cd87430e8a1e443a5833b070618e219bc33715e514ae77483bf066f1c2c57a428f845201841768d0903b616441f386f119ca1f746e0828e861719ec4aa428f8d2a0c2c1478a47161e282456a83d503de13f419b87970a561d6c297428f8d2a1c2c147453589fa0bcc4bb8792866f240427e430b8b8629fa15fc50b02960abe190806e851f291453e8a0715a60f6c0f7828f161a0bcc27e87930e961e2c44683bf13dd0a3e50381ef1bda3ba45ad83bf00de396c446422983b616446f586450c8233944b789a112d20abc4bc822906ba0abc4bc896f103e0f9c3788deb0c761b3414783bd11520afa147c94d1042207c34a893d128a0ebc4ae8273059e0c2c4d183bf028a15d42b889911332027c30d828f1b150c2e1678273075e06d41ea82f30d8e15b430c8799070a1df478687490fde1e544b2833b061607646d14229855e25e44b7835d0452093e1278966845325bc49e83af19ca25a42c88deb0c821914157897907aa0bcc410881f07ce1bc434a870b13460efc0a285711332047c33d830f04521e2215fc70b13450abe1b9870b0262268a0edc7e514ee2a2c1b9837f13da01840ed82af036e0ef420383970aaa15e47938f031dda19ac3578015062618043cd8d14855f0abc5058a8103de2922157c6c10e6207bc35e41db94ee2a2c1ab837306fe27b4030864315022c4417981db149206dc1de8407072e15542bc8f271e063bb43358b5d0f361f3a0edcb1105e625f40da8a0b02920ebc38983bf151a36443c8852f03b60cdc29a879904e20abc56b83e3057d190e545835706e60dfc4f6864300c3164c1f28060951b1d243c489ee951729dc20449ef875e04640c1830f0ab627ba544cd910f221e640ed82af066d29de17689ed934a1bfc4d048a9836e27b218dc3bd1df90c4e18d83128cdb22a433649ed8af211ea4acc3d713d9254e1f38a1e91671754346476d8eda22cc57a476d8cf2256217fc37306f20bfa032c95300ca16fa1a3c34707450c6e3b6831a90ff006c17d8ed48c430fcc0db86cd079636bc310467186860e021a3c3470ce11fd643f87f4849f01541de8e3707e616540f483430ff6032c0db86cd0ce20e8c173809681d736a4127855880cb019400f80ea947f046c575426784ce099404686048ea706e43668daf0ea519c6087867105fd1f3e1eb87ce858b0dfc20240e781ce0b1251bc3af0ace345a50fc3791e21018e0318dc894270f9471d476187b21d8244bc119112d256633b8aea8cd717442c589590d2216d433584590c690e9e1d3830e8fe71fcc4b249ad823a29b227bc9ad09ed27b63ac879509f926b63ac879513571a6427e497d87ae0f7c588497784e60eb438f4967877a38c227ec2f306b613f24b2c3b10dad01662d185d300b1258e29a852e8c871bfc5798a7d161a281c32182f307be1a640a48eee92b3261c015845d0c69255e1ad830e8cdb19b41084955875e22543ea4953803a005c075494787da164445786410de925161dd8e2a92730d6c19d49018f261d2c0c148b38cf62d4a3edc3e70fb522c61dd82e71ce922be2c885bf03da191437a47e7915e1f9c57148af86ce0d7457e48ad85fa0d32186c2f3061922ae1ec87610d3a053471448a98b76008c17f48998736388a446c3af16ca22345034039879200e23b0c5850ec1225e08e8a3e84531e441144895823e0eda449c3e51b65223608c8da28fb70eec2034713941604641d78b690fb636ec6d145558e261552440c14b033521fe1b3836913c921de38c8a7c90df0b841f18efc90c719a4356485d8ae21b7a42cc3e314dd13961f684e490ab047c33d830e902317bc2df47d78cea1f5a3facae306d627523f3c36115bd103e1b383fe819f3c1420780ce8fcb2bcc37f8af68fbf0efc20245558aaa2d9215fc3d70f22364419b81db044a033416042bd857e1d3215dc2bb05dd025e15e80968fbb0dcc20447db9622282c179867902320c3a3ecc2fb07451f5e107830c856b0f6c15a47d5875e159c08f81c683630f5c0d847cf82a2161c19d8ee703bd1ed6009827e8cdf173434643b79b760c3a021c56d076e19bc02140c3803a003c06147ab882a133a32dc3c50cb610123cdc6990d362d72321ca0709ee2d9a146c3a90519001e00383248423190c108454b8f36152c062479d82d600da24bc60b092d1e6e00980090189111e00f80110181087610e84468f0f0f1434385710dc51dd63fd83ef080e0aec065433f867e1dd23c1c3e90f030ee42b4c36d08090cfe19f85688eeb0cfc57e44e9883e162c274476d829a052453b47658b6a16b4358476388ba261a3b0c69d0dd11d7e3688e58849b112c1264097812e3ae23aac513169d18862bc81b71e06188430480ca8ea715d437086230c4110be2bb83c3085d1d0634d8ed88e7f12cc26b473d8976156215acd910ef2076c15a8147044a0d2a0d5c2250355132e2e9831e86431d6415fc7470335002e08583c3036e15dc26580f300160afc0a9431d863a1754190424d849a2caa0e4c2f503911cee37f8a808e731bfc557473594161cc637f8a068e5f1d1c0cd81151311) (q (ReplayFast.packedGroup 6 0x35441a580870836008c008825704b6085c09e818d1ae2333467c81c1031220ba042c5b70b5218d41a580fb0c620f24107829d072616dc2d486310c6a3bb471680851a7510b62048818883710446ba441987de03ec6af43ef9af210b46be408580d202121a9c35311c21c2448943538e3a0d4a1a5c41106960cac48d8433087a35da1cec5b70b6216a42dd839d0612241c37c890a873b0e7438286fb121d0e764898711122d0d4e38288e68697104421485b10b5232d465b84310c0a32e21a4c717121d0c8e2088322865f0fbc6ca432b885216c42d4860486530b9475043238952022c22843178952090a161cc6518c636a2121c4110826164c06f848e845707dc0f989b68333168c2d68634831b09041298d571abe063466580ed01ee33647518d78831b094c6af82411aae17740c6842d1af203d474f8cd8831b09046ab82531abe022c6f88cd91a76037c49141438d0e26ea041c3bd01050216313859680e700a4042892680930124039823f0486081c62f8c5118d206342ea8142831b1b4436784110bf9050e35f8c7080931704039824318d201cc11f8c510d7631c4024817b033206340c28c65179a2f9c2668142809310d42ee80491c0e1062039c073058608ac35d8c7085871b3c3658317116508ae039825918d101ce4ca8c6918a201cc2f686b718e901ce10385cf04560b0c62880731516317c36786cd185217a435b8c750d561ab426d84eb06522a8c72b8e510e6d0b0e4ca8c5100e62a2c1038b8904aa173c1158b8306462ddc2f4805316f60e841cb86cd073a17b42f5834d171e0b0c5c68e1f065a0aac3b586970f663a6a191c22b17062ddc36786cd0d6e2e3c1918aa309d61aaa191c5e900a61b3c36686ab1d0e1ab2115c6d10d9e1044408407398a21adc1978255073a0e5c1a58073045617e463a422b88221b4436786cd040e16fc2ea8c6915421ad427386cf0a9a1b342a986ad09e501ce1978255073a0e5c1a58a8b00e608ac63485c1086a317a115c6cf0d9a08ac3568b8e84570cac191822a86571b3c36686ad17e90c8e195818506461f0c1a48c7c86471b3c36687690ed60c8c1a98e4b09b61ad463a422b8d9e1b345464073951632941978255073a0e5c1a586cd0bae08ac61a8b7717b630b461d843500e61cac6ff8e69083501ce0c2843500e508ae545832f04aa08ac2f98c97171e2fd4643843506920614756876a84572a2c652832f04aa0e741cb834b0bfe08ac1958be68457175c12a822b0ed61ecc54784db18be106c2e0843518d117065458b80865f0e741cb834b15160e842a686cb0d9a154c13685c1119a175c2f585ef058613e41978c5b187631345fa8c9906560aac55f86f715810cbe6528397073a0d2c46a832f07420e5c16186cd188630b4640832d05561a5a197c3a1072e0b0c3668a7f17b630e419784df0d2e2c2c31e8b0894ff1b3470f832d0ed61ecc53f8bf30d2e0aac5f0469795761a5c56048d587420e5c161839d069630f46128be318a6316419a84df153d2336103839d072e0d2c545826d0b9e170436886cf0b7e15342a9841109f20e741cb834b185231d436688cd065a0cd45f148cd91aa1a5c4664aa398ca2e042198c5e8b831b3c36685c095431afc64d4a9f85562aea3adc75b129a25fc0f8893c8fe301d43f88a17942e07d40f78a2e942f29940fd8a16953b317c2188c64951f1b343574a8d8d5a30ea545c257132a096c63449958d863142328ccc90862332a16dcdfb0ca20b6a30ec995134e18744c949958c3618644ca4a89877a073253fc05109be107253dc11b057a18e253bc3e503d1291e0a4852f06b60c82508c4591bad27e62f48e1893e31d2c0e5498b9316126c4c94985894226124f7c1c513db1f342ce49e3877e1b724eac1831cb601ba4ddc2f506e226ea4dcc717127d25961f886ee92871c044a148518c8a1644246445b8c46116a339c6290d061b8a10cc5870ce504ce099821883c70f5c0f141dd84fa07720d4c3bb0351064e1d78192873f0e7c0008615071a0a8a084c05d021102f61d980bc9067259442881fd106525960f981f7105d044e09181128b0316042c1857f14f513c62c584f08bfb17f42df49558a2e14544f84951878a1b8a497c207125d252e2bc86e284270f0c109494983fa201a0e4c1b9039124de1c58d8e9237246c6be492f84160a7a48dc4351ae9044e25d8112805300a448d81fd125d00a601481f3123124b64a881f7125924861e28f2d0dc524062ba8472816302c4012468985ea0fb41a5411385ee044a264c689063d131626484c4814305640d64075814201d405089b903fa2842050c201014101d60fb807491830fb435088ac8e27145c389488d826e077a389c5030e251f9636682f51d191f76798893703fa24823cac14b1a05017e02e805f0bc91d6e59b81ff03f224ba21dc37d08750ab615682a91a4900fe05a803e8ea704dc0f047438a2e1d0a398c73103ee08044a447438a1a278a398c91b03f22482389c50d13f109460098250820b0ba404380fd090e0412360ce5b0361057e06f815e8d7b0f6c0da8a8883c7161c0a881e28cd716ec2d486908c870fcc3a946018ae2164420586db1b7e11a41c386450de5170e1f580688aab037c3fd40cf813e186c067452b87ce14aa157c1190296142c1ed82ae8a570eec77f43379e4e252c781428f8ae2) (ReplayFast.packedGroup 6 0x410182ed083509860e7820284b7164409542438822104c24a408f811e04aa07ac12b01ea023e2c88203011e073e3868348826f00cc10140f5839e209410188670256000c27d85910c9222d41218487095203d42aa83ee81eb04ac1018563000613ec3fd88830b0604dc101870d121e22d42c183db03be051c07a825b05d600ca07ac12b0d9a000c2088415072a1bac0c680f484b71074101424390ce158c2088413091e090c066888307de0d2a111c7011225073e38b82028383128424d88f0831b104c20a84c7098a0632095c5b70b62192c09583e3073a0efc537412b86a6080a07ac4f90a45033e1d980ce818b1c5c478408d86f2100a025c2dd0095022e2db85a90826111c23a8477002315d431940038022080c00183230e0220aa029c3fd1049000e101800311de1c1447540118406014c008808b01ea20ca045c08b0686104c04684ab0aee088a046c08b0b6e16a40e7801100a6080c2db85a90c62096c0e08261018a07e41fc88d711c2023446c40c580a6080c008825b038209840fb80f5018a210207ac08b01ea0d0a062c0530406004412d81c104c207dc1a183fb0116143406284a91b09031633d86771192212c09580c484c316dc2d486310406220c43d888710fa023630b808c838315cc3d5408d8a1a336a045c41b0405008e40381f3101500461a1805304061b34208859500220b0c18b8949094a1144046880280231fec1a18053090e0fcc2ca820308221144227808d04c2098c0458011011e07041de84008023095c1f98203004600442dd87dd02621d442bd813d0cde13521a1c0530006248c2aa881a80a7106402984a50685107638d870d11c23704487434380a60d0c2158d428687080c208849906861144227826104c6022c00c82570aea10240e0434389321b3410180030822104c47583430b22123c38888ed0aea240423a8da90c2a03bc00040538406000c20e805307f71264101841108a2022c00c83fd07f51076214841d090e10ae3668591180a36a42158202883b16442098411083a123a215c70d0a1a1c5c47c8571121d10a66a1841d84061064254841b8e2e2092019c71b0065106610180030e2e23aa1fec49f10390b562b182d483830ff40e088e087fb1c4438e88e4803f16dc00f840707460bac13f40198932006207ac41101e90fee18b882487f3221c0fc88e487df220c0f988668697160c1ed87530b3900662c884110032104c00f8e0109190d0e41284a110350cae4c5849f13090c1621485290005095e0dc825685ab07f42ce87cd032504de09b859c858706dc2bb8da884bb0f6c4ea425b8b5216ec346810b0d15073e77681ce84af1b34333424b8ace19ec6d342418faa1f142604223816a11d2101c90304061c6446e420383b620840f5c2ed03ab0de420441cf8c6a3c0a0d7c3cb03a90696011801906861eb20cfc3f31e5506362b884d6829f0bcc1ae869b0f9d03ee2538900818b0dfc06240f5811212a422840c5811206ba048c57109a1023e36581b70af236a2042c0470301014e474849f11d5013e0fe811b13dd00ce38b88e08007000c28a80030066141c47f4033800600cc28a8519108900ce1a58087000614540018511006623da026c3e51d8900ce019834b0852104420a84ad03d6067c278404b87c63812019c0030066012c1a5826304c210b41a58087082201341a582631ad2098402580031a72065c204883c809b000c215834b04c61b146b5404b80060d2c025825d04c6104402684311aba0ff469c404d9ac20ff469e404b80060d2c025804d04c235641fe8d34809b01342188d6e809b10446b4404b87f20fec025804d082234e2026c4311a79012e1308d28806710440198d77086e35ca019c431085635ea001c41b00060cac1f740038656024420d834b085216a420880190022007c07a808f1afa177466c8003050200cc6a882530482088c6af8d571d3e1944062847d088d00ce001828100a6106c6be8d7f0122336407a843308220c141a580110826105400f82870516357c3288247018a355c2368559090636043268607056618fc3f1814e8007106c0488d7d19b201340298d7f0bba00442148019069603d4047804b1aa2000c101875d1bfe107420d834b09b603ec6c184df1a26069435c8d6c80073364001803319ea067c0d38d131c8e34ec6b681d9009e220c6ab865d048e357a025c41b0bba004421480190696023c12b8253048235b46af8d570cba0aa4025889f0ece10ec3c28085118903ee07d8d57049610d207dc75d1b3216c42dd8e891cad03d6029841b069603dc07d84191afa106c1a584110ca235fc0c682890cba0a8444f4091812203d42438d8881eb02440298d870c9e0d2c07a882483831c544874091869603d40298d7f090e36043268824810b0d9c16a4053869610a402980f708de12b2029c085094e104c042846b082a185412d834b00a602442ac84850b260cac0e08caf101507066668011085200641a5808f033e351467c81cf0382201a048c5b70b521b2c1c783a10092323c31982610539014e042846b08360d2c2088651058610f46af82471aae014c2418d81090a336404882b309b2053a21ec46b058610f42418d80887b195c2538824810b021421484ac886b1b0c6b6443388222a74647425b8696104418282610001021669d80850b6e16a431886351dda))))) (q (q (q (ReplayFast.packedGroup 6 0x5c106801d0746151c0db8557000a065c06480f708e5069e0078021034e04f2145c42911390a2610388c710d2241408c81fd06050a1e143828b05123532143ccc5050e331a142c1c3080e10241de83b90b56003c01085bd004e388434683f5040e0a1416d842b074a34c41438d1e874b081c20a83a5195910561438cb1074b061c20e42db99da33c465185c70cbe0a1c01682da850b081c218842d0daa231c434811906060a14482430399c20a1c66e4283883219e420a41c3800236bc0e18027083610241ab83bd07720e941b98283117e210c0ca8861120a233c08c856d05e61fca142c42d03fa111a0e1c40904c6070a141c28303fa21a43888864850721243888846838700046d783b9077a106c204844306ae0fd40078021010e0dcc71081c310b620e40f7806110e5070e2d585bd0d1a00046d783a5050a070c14185b90b56081c3198d52850b214c450842b112215b417986790fe5070e0e18283885a111c0fe8194838716ac2de868d000236bc1d285b9038618cc6b241c38b5616f4346820904160a0c142845501da0b0416c830308b620b4424883b106e06cc0e186c707aa1e842f142d999fa33bc669866305b1116e08c8857059e219222ac5b90b5618cc66744438b56003c01085bd040e00740608805102620341bf8e2110021a340c58119197e33b41428cf08837106c1de840908d20ef41dc83f5001e0084131837f1c42110c22d88c6888716ac2de868d040e110c22a8d3119d6347c08c82850086212222ac209040e062c216811919c2337c66e8ce7050a198c65e82d901da3342221c42b19d61aec673441b877a0ee4104800f0042081c20d888f10a609940138e2108aa20d220dc3bd07720e94104800f0042081c13280271c4211a420d844288d321a43858864888711ac221846888d7212422a88c6883716e42d58207083511a62b686d7085a115422dc70d117d11562dc85ab023218cc674441b8c66106a013c209040e009a223c67910d1065e0078017003a06dc0608004832b22fc33c89048317209c33c8812831320e408f882c82eb05d40c58195032e327a0bac17519660624650417582ea061c679443d8232217a21dc8690c32214a21bc11b023a216a183c58702960c1a155c2ab0dd110d60db86cb079636ba219c8c70c32230a218c88f0cf22282216c8390cf22122215c88f106a046442944298e16228220ec8470c32212220dc41b1a3a0a14696441b85160a2468c4419918e19ec47d44158cee22f2209c2f3127110460c68de2881b1a8c18b40f587d209d416381b7078e0e8c17d82fd01ea02a405c8024880308b46ed43fd8c3a256c4af861712c10fee0a8835d0d360f5c6ce43f989fe19921f7c27d08b50e762538e6e872b037c7234349961a0d241c5c71b15fd0d4e1f182e10ea10d2658683491e4e3c0c36583bd036e26246dc803112f63b7474b83a307ce0cc21a5c2ad0de10d26589870d16190d0e3868b1286631c0458a432f8d461a7c03643238aea19cc36581b90b26284425a845909261a4c0b0833c853329b414c806e8643107c27840f584ea03d204ec275013a0b7c07ac2c11b5a03d414e43178b1a1bb2188cce515790c1e0fa83d3060b0c840ef42418ace047c12042c5829617da14cc7c10eb10a4e322864100d9024e1498299074500ee049803b00050b0e6ca82b1870e074a156c5f31b7e182409541618c1217d4036415982b20584053428f8b0622342ce42778b22117432084928007000c6cb40838006020a130c003126d097e001892084b7000c183425780060a3a122c0030715090e00186008447000c45742118006251a102c0030421080e00186028017000c00541ed8006176a0e7c0030d650716001861281cb000c07241c180060ac20d2c0030661063600181ec830b000c399416d800605b2092c003024905fe0018f2c828b000c4c641098006042209fc00304ed04de00184688257000c0a2406d800616fa012c00300490116022818500d904464bb87a6821b043408883871b1d02c608d81c4814f000c05380b0820f000c0568db081eb000c2e98732818b00343f040b38952115204ec27505be0b1a008c58f0021000e0018136811f1ef42934051819a0142045c5951bd5014e1b68dda80a30ab42ef402381660a72001c203000628d4011404f86da04c2019c3b30c7100be0bf83a280471c5c111401f871e101a00cc50f009d004606e832e800704ac0018203002216440e080190932104401981cf0e2e0f9c09883bf080e23ac121825f08a5004609580030032080c24c85b70b52104420980111e5e11d405b863300660f9c1df840701de164434940198406014c00c8257002315d40e74003826e03d42db85a9031a000c008801f0c660efc36f81eb0cd5007e0088f1304c1004607a801f0b6e16a40088634803f151c0958003031a0f9c3668261077e04c477289e3003e0c44335400382560f9c79480030256023c07a818d04c20b0c1df83e7058a080c01183bf088e0f9c2db85a9027e149c182852909b613ac0988407048a00bc31a84a5011500be208840d0dc233a46a08cc31a0a348c062825b005e02740288107040a1ebc4fc402387ce16ec01181310b2a01540f480d103490b0e07a8261077e18543708203018a096c30d882484b71c5c44f418d84b604ac366800304c206342b88f130c2a) (ReplayFast.packedGroup 6 0x10420acc00502b105860028160831b0014149418b800a0cba0bfc005055903d600280f4820f001408340a7800a029a001c0050005020e002808282ef00141304171800a097a075c00501d505b60028256828b0014122413d800a0c2209bc005048504ae0028222824b00141084109800a081207bc0050405002e002800a81e300140f640e5800a073a064c0050349030e00280e4818300140c64081800a0c3a036c00502d901960028124808700140bf4025800a0512011c005021100860028136803f0014095401d800a01b200bc0050049003e29f81e8800b003c0d780c104c6001411781af074a0dfc1b9837912ce3bcc00e8017004205c42de85ab04c6082c1038005004616e42d980650d1a08bc104880f031603c4021801f10921bdc426401f9052052400f404399aa0aa4685401f8dee221200ec0f711a5003e007839f04c600141dd892f0c2a00041428385013606bc2d985bd1dd210241bc801d0d5a34fc040801f0085020637b886a801f06bc13382630b56003c1058017004216f41038081102e00141c283bb053e030c23883a706fe0dcc1bc813d0d1a032426b873f0a9205dc53b8072819316ac2de868d001e008409e80c9050633da1d3c2670102205c1d2c263081102060608263000a0eec04043a1819a3bda1cfc1af01810e16131820b040e1ec4002434b878600fa131c1af04c60bb40604335813e109c0aa401d922a16cc2de86ad003a34fa117c1b7077a0a12073c22f01cd0b0625a8a10856315c404e42758796252a04ec5cd0b961b6a006c1e703ca14fc1584009801a00240bb409387d209d416082370d960f24049814503761f62049c3c90d960fa413a839f1bba0272024c049012506261eb81888163159c058424b823e092a029c3e100a5050e1e28142865b15d433940b3872602ca18dc349144d0c3e365847a86131b2c4544307837621fa106c20d0cd90c0e128854a84c30f0c130422387da088a02cc5cb00b10b6e1b1874085b30f8418d421d87ae13f20e2c37d043906961f681c481670e840d240898112148405942b3894e00ac74781bb084a029c6fe42ab8b1a379c1f7832e81a7116425380d2853b163419786f085171634144c3bf07ce0a1e1a58dea850b082c10686cd07ce0e8a011c3c7004502062dc85ab0416081c14e8081125d030614280c10e16238a142c0c111bd06be13382850512237c0d782670512237c1df828704c50a2638b8285850a099c13188db077e1bfc48483e7050f0bb420342858b7216cc2d585bd0611099e2dc85b30b5616f438c871b0611098e4118717103d07561ac82f3074d06be1f381ae83872fe45d782b3181906be38b87011221069e1b78400832f160c2974195859a0ffa0c4c15107f105f62858306825b144c53d40ed88a2098c22740c98192062441f40c9886e10f445e40c18e321c3c48640278af206ba002c1d5000a0f8401383e70182234a013c02701831bdc064402781da06d406486c7018200141f183e7079a232c45188b907620bcc139835d0f420e1441487f70f1a009c096830f109a23cc08c8f0910d503c62d985ab0b7a1ab43468d670412355400b8021066a0cb46868d5b06fe05c2076c0c90da6030400283e307c20f9c1f283cd10da21cc444887510e203b443a88890b6616ac2de86ad0d1a1a646b340ed85e609cc1da8809004e20c41ad80ed0d3205f2076c3b50f121fbc187812d023221e4784884e8193030400283e307c20f9c1f283cd002e0084064886d110a21cc444887510e209cc17983ad01e205c4418835b01da1a640be8789061e045408c8989109d05f636487f90f221e6419c8537055503b61f283e110ea0d6c1f388890d920bcc1e685b30b7a1ab434c8c4b1a66343c3cc817d1d99032600283e7019224540768027105103b600283e707c622e4451827311960eb406080ed059e2442076c3e707c2234c426835b0292008400b83e502e20bcc0da83cd17be1e643c48cff061e07bc08a898910d50326060800507c603c4064888b01da22da064c0f1019200141f083cd102a1b240da8813101a200434c853481e316cc2d58209040e0dfc13340c9818200141f180c9111622dc01380ed87c20f8c45388a505e60f3441b814906b603b43c98eea81db0f841f188a706b60bcc1d6878b061e045408c898910ad032600283e1019203b401380f700420f8400b83e502e216f41f385b30d5a0f3407888390d32052468340f18d9206d4179897709ee20d2013c087004d03b600283cd0b1203243ab81e107c60f9c2dc85b30412192c02840c981da16ac2de80c9118e22fc0fb81f3107203c442d40c98d9206d400283e1079a03dc1798977019103de38088ce81db03b437f88c281db00141f083cd1a1203b2078c0f10d223c9a076c79301da26ac380884281db233c0fb883a81931c0444d40c18182001433a83e7070e032436f85710e02232c33d88fc819319d445f867b10ba23d2060c00507ce030448a8701032903061f386790dee232a00fc67911961a6445d401d8d322342002c01f001e082c00b820d003a03041df84350746000400286150dc20322060c5ab0b7a070c1428409051603dc1dc83bd13be1a340d383f5001e081c00e8197050e03040768263041210741448433023210ec432428985b233c20cbc1a7085a1b5414440f7850a070c30a800f0416)) (q (ReplayFast.packedGroup 6 0x13a202cc37900b1088618d8155152504fe012842705460a8413c813f0442007221fca2902aa2a5a1f4c49b093e2cf21e3ca5102aa28621a2c43f12650c26176838e84bf12cc22a417983f6097a0b0c5af02c105d60ba817882530f1c09442c1861228d2154c3af090900f62a882a8806b00f401a424387c2090a12ec6cf0581093623d824c80c70d1403141a787d2069a0f7c1ef04b90e960f789d4827b0f2c09e406d8e3601b2117c3d107a6295a036c06d08f503560668147013b11b42224081878a010c36f406d88e601b404086e5045e07f40fb809d0c42298c24f8a66813b121c3ee4081813a01b46f6822f0b1a03545338b1f13022bfc2c18517093614bc0a4836316321d6420f8747033604541d28b23096615c4187851b09a613bc36c86a302fe02021d2c11b02ee28c2117c9e1093e279a04ec06d07e6126402a80d5163e260424d8b1901be107c0f2847108da13ac04e844e81ab127c161406d8e36124406a806d1586272c529855f045e37b455c83d70749124638d849108e511162c5841f088a37940bf84f889230b0c248806d09ca122a1d2c5170749139628b855f1bda0f6c14781490e2e2bfa248c0d50869122e38b89e688bb107c2548e8f09211116254844481ab1c6c06a42bb859a2722117c701159100662af8018826b1c5c563411d8f7a2b9206ac47307e601a421b4019813e0062056c3c50d0a1b72051c21f064901b638d822e801b163c145800d015a028c06a806d03cd0266363867d06b60bcc08e853c801b163c1458135001a01b406a8098845f117411782bb08ba27a40fb85550915117638082bb08ba07f40fb8487053a05dc5354487946615543f8445d8e020aec4f5855502ee01d21fec4a90b9105de6dc80a31dda15e40db8f031e4e174431a845d0c82131c75b817701b63c7a09ac3c3026a073215dc7dd0e620b74380898301961fec31082bb090e0ff226fc70113d51366310847a85871c5c58f40999b2a0e4c04c82c289a3162c2528ee282c338e40b043fd8c6e11241fe8d6285bb0b74266c7170e0226a2263c6d10ec5125e4568e83092d13164d4849f132d12ee38084ba897f1c5c380870d16d512ee38b8a0e896b1c5c54244ad8e2e1c3450644ab8e022b6a184c3e706110dce2b0855f0e022d3216ec2dd0fb610da173c70d0e2e2b6216ec2e7086d08de386871716ad03d61b98af880970b74025823701e912963658571130d12862b18018892f109c15140918966024224ac58d09c904a6094842880cb162c03244918b1611b4248848f1bca13e415486a9092911b620f87a28323086c236417982f232746548191195506ee0dd8dd0892b3ce4325448b8e1a29a2244c70d15cd1216179811912ad10de38d8436890700e423dc71b08f511f61e48571061e1b7c3128021081b1914206447b8e2e1c3459744738e021c5c59844718196015434f818c88df367c6f7446d84f200720b8c57502e111ae08481ec88ab0f242a084b90dbe11546df44698972109a22dc1bb0e790aa62c682a88243116c090836b06ce274222dc12113b20da456e42b38a1a145c49241638566007204cc5430131056e0b1815a885302a421444558c561a42228c50d0a2e27f2223c55d0abe2d02221c7171431056e0ad8016887b1c3438b89a688771c3438b8a82886f1c5c4c044358e2e299a219c717136d10c638b8a7884eb1c5c3808b60806b3c9401a8274885b1c4c3aa89fe88573c9c4d78f02885302e400b44278c56189400e441d87920dbc17a818108821a14340812a88371c5c59344198e2e1c6c593430b85e60d7418543bb87760b9c44940ab815636f2153c53f054d10563678ddc88231abc3cd8d3e88131a3c6a54401822a389a1ffc3bd1db50fe63828b62876b1c4c2938d2a87571c341d3439f873e2d8c3888b60874f1c5c5af43a582920a3a1cfc7050df62d7a068c3f30d9606e41df808b01a2025c7358054872f262401d8db8871f0f9c6e04385933a1c5c4cf437392b214ba197c317081a0202191c17f02c213ba101c58d070e0e343798f3904050c3e2c684b30ae21b2c36d8dbf0d060e1c1c682030c1e1bca184c64104050be634a8f2885bf15c401086da855b129c736421589720be2040c6cd0de604041c380810ab2182c6df40658a3a019205dc21509661654156803680cb15bc03240ab815602ec00b42b38b9a172c13a40c381c6030a14ec58f053904e625985730d0e04e426b42a98d4e0aa427242ad891613e2155c58f009a0f946dc8989007607a2154c48909f10a762bc80df03ce0b0c79980a300d90a4e2bc8288851712ec0b481271ce10a262c88206801b003406ac0d901aa005a143c571040d0a162c8820885070fcc50f426783de01ba131c3e10f0109861758ea0837b0f842b4406588b2261c25981bd00ca058c2128ef080cb0194268425f87560d946d58182848319ec120425785ea0dc40d1400585be0012122c11b097d090e1dc8e16845f1bf4111c71b0dfa1c343808b328423060c2cf841282430d841b1835d13a5043609081068187164c22c8577018604341cb838f03d2000c6c7410d836e04342ac420987ce0efc2ba820884173bb44c781991e05024e3048496800b00140494209800a0a1a103c00505110816002828a8407001414e41ed800a0aaa0e7c005056500ee002803a835f001419141a5800a) (q (ReplayFast.packedGroup 6 0x8142238019097e09d479386750af213dc2c0855f00d6127c2628a851d0a052c772811515b60f6c14c830516b2042c1b4844e80d7006413a84f70b02157c2ce87d11b2200642c0834500de14bc1ed832101ea0272025c0050096081400c84bf04ea3c0c79385d10c6a18242da81990af213dc2af83df0b3600643558e851a7e378421f404b897e00142bc801909ee16042af806b00961c0408b84c4809708141ef8579022e24b42ce87d11b220d14365806f031e14bc1ed80cd0642012c04e406b822e0e12002c019097e13dc2c0800504ea01ac24f859b0e0213145428b31149a2acc1df81550e92364413383db15b60b9406a406b8abe1444035859d0fa61d2c1f4815501cd14462af83df868a07dc0a583df051d00161a28019097e13dc0028205003212fc24f859b04ea0f2427b8701098a293417580d58296144419080d503121ef45ac451187c23a84201844f06ae064c27ec119057913de2828274800b160413a83450abe07dc0a5859d051e1f441ed83df07ae36440c780cd0642027400284cc89e3042c2928d12824304841c08d0089df0da41cc44e986de179219dc76512c90a7e14f87d70dc50b261ea833a845b0384116402f8b2a0fcc2f083270ff606e436683bf011604c404b802e845b0b8c11682c889830bb477444b586ae04c2119caf90326292a0c0c2f507da0dbc0c080430d4a08cc6ed41259d260492236c67b13591176749812a87ff149c68143998a0a07dc44042d985da0b6203dc0db00f50b0e38d82c286571c5c53942ff83fa24ea163c71b146109f638d8a9a816715c479d830e8033006407480b280f701ec08140b38032339405940a387960fc42c680a31bcd09ee38b89dc816712ec00c8ce5016503d625f83bf10dd039e380845c816703d426640a3858e09ec34f86a301ce0e6413e80b3028a010c05142f18af23c0c0cc808081eb03d400c82cb99ca0812115c71b14cd081638d847282df0b941ff40f5803203d4772843a81eb006407a8ee5003103560fb855f06420f5c06a40f583ee0f8c25f858d1bda1bc434a8f0f01e901b638b8b1280d707f40fb8a1c809b01344de81f3136101360fe81f714290066036832b0032081402684550879013616e8073009a05bc035891e82df01cc0b7870d125501361f3858d03d205a402681b90d9a0efc0988deb0de2025c34f82ff074505be02680cd07ce16340f4814702de06e416e86cd03fa24d449883d506c611b41df838f1bd61bc4165863b012e1a5472183a30ef60bc46da420580da0184195806d003212d426082050af208ac269c717138108ae38b822a898312b425ac32b00da00640fe81f7096a08142bc8442896b0064242c1f70875114e0fb81fd0e1a286a195c4bb00da0cac22982ab097d114e00c844783ee0d1638084b4865701b400c84bb03fa250c0fe81f700c228643828a1c80d707f44994019803201ac38b8acc80d70cac2c6806d0032157c2238205050e15e4238845305ba145c1a28485094201ac38b8ad089431c5c5114485893e25aa238c717139d114e223832b061201b2223c01905cd10fe3738d4886e7055424d89ec8657006404ec7170955006603680190ab6157c2b0809d040a134a04ec0190ab601b404e83bf1b7e1b7c2e8843f06560b7422383728657027400c843f0ab601b41df8dbf0dbe17442af85630656139c223c635036e131a21fc701088d0dce2af85630e0228f2195c55f0ac63bb4273409d86e6006604e801903390ace38b8ae884bf1c3451d419d8e2e264a00cc06d04be027400c40b18e2e2a9a035c11b094202c429985310e9e1d343db87c1087d00662c68deb1bda0b7421e8205050e15e415984711372033c0aa801912f6266c494874d09320cac1b1830b02361d1c160841f033a25c4056806b1ce6114a00cc09f019e05544cd89290e9e1d3400c811b0f6e1f042998531087f119421f84c088e30b7438b895e88db1c344a0445d8e2e2aca12fc4cd013b01b4242809d04be08146f6857908a211b427383d508ba01b438b847089cf1c5c51c446d8e2e27da22ec5830b1a0a1c28b87170292139c59f44518e2e2c0a12fc09d04871c0438b8b4a813b01b404e8309090903562c180d5093e2bec58a820b8232291a06ac583051e0b540a48ae0813b01b4380809d00c212d204ec4bb090a1b2c380806d0b060f6c12f809d07d206dc7818f27041626246dc81151d2e03543de824308a20c8443181491a7e1adc18240d59e063c9c2e886350c1615e40db84d0813b097c1ed84bb077e027422787bd037a160c06a852f0e2e1d5c5ac846d156502761ed85830976060c3a48d9103c2077c29780cd028e0c8404e82d508ba255212fc25f1dda0fa638b8a4c84bf0bac1ed858309760efc12f87bd1d4211441908149051e127c2738b5886431c5c58a425f87b6160c25d825f089e060c3a48d9103c2077c0668147013a0b5427d832112a9027624c809d07d1113e38b8afa887f185422740d5837e160c54b843f160a1d2400c8d910932126c0f081df01aa2c02273c36302360c12272c70d09a71c5c5a4448580da1214248c0610875121e38687171561121603684bf0b1a0f9c37886951bda12b40f580f4811b12b407a83b90e1a1c5c55882eb011903d62c1870d0e2e03d4589447180c229ca236c74b006511562bc8204889f19d44f144458952) (ReplayFast.packedGroup 6 0x4ae2b88190821b28dc3e2824a804b12543228024807b0fb401e810d18d61072086c625030100f67768a2f07922b8c086809b025607645948a370e9e1d343db87c1025e092c58b8b250952107c0b2803d10a20092095c3ed079218943158297052a04aa086c3c9021a039a0eccb210ae21b8c08b815d84f211fa073c59107da0ba408282a30542039c37a410d8c560322048c24d165a339459681d5165a2ca454c861b158a05740868a2f0ad606541d98f050eee07440e581150f721dbc3e3879115fa076459280911642362c0978ae3162e147c1be8d8c83b30fec10c825e82bb2a645948ac5059e186c1f6815d01f237b45328a2f032a2c941ed856b0766033c2c38f050b2203241fb876f0eee1bc42d2863b0ef21f1c0e886951c86072c0ec811514c22c842b8811709ae135425784fb09c107562aa8a64821b2bf46dc898914e23c5c04d811516422b8c3f3867b075a0bcc3b98f04806b112c01a871916ce04340b6c55514f904367768a4516ce07c42c8810d161a09145ad840d02da0a3c5a8410d9dda29145b381f11bda08bc5ad407d87920a7a03bc5f100ee372a03dc3c1019101de30284a900f500d6046871916ce33945568ad3059a155453e83d3006a29140f880bd06c208a458640358aaa29f42bc89891b4229c408a8af316a219ec01a8b0d03aa1e243c883fb02ee2d6a01acdb9131204342bc8da1006a01dc03e412f893a118a091c123025e005a0b1cd9105ad03e62bc8da114e210aa03bc0db00ee15e46d0803507da03e41bb823104ee08d4460816304d502ce28e84b301650a665178a99019e10e2147c30b15e60f0414086ed050f1a7c0c5842708150a0632080f7031a062c10a416d87920c3c312816c83470b4c05e40918a3a024209fc51d1d010096353816506ee068c1a882fb0462009435383ed07920ba41bb8497034608c417e813e84cf147c222425f96421ef457142458312053c120cb510f7a2bca103ca811622081c557422f87922d9c06485a30b4a0f040b68af303062d42114c65519ca032438c8aad045e2b4c1668335017a18541b380ad15e5081e3608154832b2a6404f8a2e8323045c371412b800210540954183896213fc1204153969e1f545774127824e0aec4f3412785a20b3c4e141118136119a046c9270e6a02342958053924e04445058a0704520234772805282233394029c927138e281c4e682cf04e627d430d808d022226d40d983b3013e3c143b787f90ef201844df83db024e282c364863d0b123b2415b86e9044a1a5419981db00a6276a093ca070e160c245044111811a1cd41498706820f0f0c0a98127020e074a07ac3d106b20bcc088804a811f1bfc505408d93ca1c64503408b9232027c48e404d816200bc00c808b03fa0bfc026819500ea097a045c02f058600bc27381830a0a006401780b10392023c07a8595040e156c02a808b0be6114415287650d620534334808d13c60acc30f863483070064017822081eb1654103855b050e03d411082b303061d343e0871708da2cfa047c02f09ce0724058824502620d5c01780190ac6099c00a83850a0a06440d48d03005e006404782b284cf158c1ab836d04420cac1598505029606a2122c0190162072403a802f09ce158c11085050656052c1228015011a0acc3de85270a0a1e541954245839208ce1df84c084431c5c5a141c9805e13920d5c35b035313f40c1408d811a060a0cac20103fa28b20c8c14d0296296a0c7c3ed0dea06ac1aa41178cfe1a0c09540f58d9a0f140e4808b06da015430886a50182010c05685d30629039e35086a5032102c6017824280931e1c343860d063e01246e6407987ae1a6c03c408d82320da415e406b9b26012e1d483d1032900be38d8717005e00141028555130100be00c804b00d6001401782dd00eb06a4017406b800a0184266405b8e02113a027c70107d1012e002806108790016002804b009e0a4c02d81f70869016e002804b009e0a4c21a80050096013c1498f031e4e17442bc81b70032016c31a860b0c121c5c3668b270a0a052c2c883f70dda15641e68695095e01e202dc717000a012c02782931302012c776804f800a012c23d8485087600641d5814b0a0a160c1de83e70b22339437882e7080a1a541ed8357058a0c14200823680970014025804f00ea10d400c87170abe28c4593850519ca2b1c1ed81ef00de2b943ab87bd0f7e2c8c2588244809f013c0fe81f70885013e00c806b009e1c5c1df83e714f20f1c3a487c7129e164414386f114ea1a5402d814d0982297a027c71700d6045c0a585050b06039c07a87bd009e02343ab874b044205540c480b081eb12d407a4117803201ac38b8583077e290c55581550e9236442978b0909820e12073c3e70b22339414386f10942039c52040f581ea1d243a68d910e8e01bc1cc83db0232339455b40f5829614141f3855f0306164467282870de22adc57680e78d2a0f6c330406b8a560b72025c00508a6093402580190756121c21d806b093e339417383db00de1d5c3a5815501ab1c34525406b829614142af806b051d012e025852b00e50236297806f07b60c42025c28100320eac1f3843b0096127c21e82eb01aa1d5c0738ea106861a6c04640e78e961c3411940d580de01ae1ed8ce505cd012e21d814b0a0a157c14783db1de60b9a002c0050096)))) (q (q (ReplayFast.packedGroup 6 0x2c92057c1db004a012c2ba8a2f016a02f2025c0250096014e0ed8a988097014c012804b01d602bc0ed8a65163a2bf42b580cf07ae05241088479158902be01280ae81d7076c57140af83b62c74052c0cf045a2b12025c0250096029419b8f031e4e174431a8f030c163c9c2e88579036e164437684d10ec90296012804b00cf15e41e581028097076c51740258e3202bc38c8025168a00dc2308719004a2d145568ad301d6019c586816d131e29140f8827307a20ea41b0804b0f4a36440b181b1019a048c5ad40678e32019c53e8025168a15d407c406788c21c645568ad307a2019c50381f506d6029402540678e322ab4569827301d60ea40128b450aea263c52281f102560f140a1837116a2159c03387490ede071c08a8e951b7e083c0b840678e3204ac12b8b5b0b0e0dc417a83c5004a2d144c78a4503e20fb45568ad304e603ac1e88d9100ce0ad2095c719004a2d1456980eb155a263c52281f107a20ea4579840f0e3200945a28aad15a603ac4c78a4515e637b45ad858703e20fb413983d10f4a1e9c6c882b90e96077c06687d5028e04bc09541258f0e1a1c19681170249019e0ef80cd028e019a0b0c0df0b26129c73681610d2503e61f580df03ca05ac0b380f882fb129c2ba8df482f30f140bf8dbf030a376a0afc5c51d8d055e0dc85750d96116403480df0b26129c0af83951cda0e1c2ac81570b5e06bc25e415d88b2057202fc57506e2017c4a88117034d017e1e283f10d0a017a0b8c6150519059637a81170679057622d81058b16129c069869302c21094082415b82b6188c314846b03161a0410a415b8aea25440ee81710d0a191c0f641598b1a15d43658459094e054e091813788b6036c08441238b1a15d43658459094e1a4c22d84250213029c6fa40a183c61dfc721405f8d0204dc0848ddb07de08e40214017878a0bd40e2808706e20fb409f805f01ae005c09180a0827f129c043837701fe05640978066827b0cb42c885751cda09dc322817f031a008444c825c826f15d40bf83ef018100de2c880e1006d04be253837707120fb42ba834f022e3c02095c7a70e961e943bc8d910b22129c736827701fa2b3c0a982730b0e13742c8845907da15d4365830702fe03f40c7839b05fa169a07ec57502fe03f208bc6230c520302082c0a71cdd040e36f8dbf0ba2032207ec32d022e1172033c4a70b2211641f685750d9639b4247817f060e0d4403380f9814e02f206ec36b02f902f62538df480d718a40b840378c920ab2012c46100d61c6458683cf155a0ea40128a7d07ea117c00f817b067e188452281fb02aa02f43a480eb0f222b4c02a80dd0d2a00dc0a3841315e61ef40968b50815f1c0c5b3406b88c200941fa845f003e37b438c8aad14fa2d6c1d4836b0c42142c522856b03f605543a587a700962b4c06e8037028e06a453d8240804b11841fa845f003e05ec035833f004a1c6457983f508be007c5868149155a0ea40fa8ce50f7a2b4c5a8804b0a2629ec3d4872f148901ae23083f508be007c0fa81d707da0fd42c8822901921bc42d185a5027a1132012c3f50caa0fd422f801f02f60c04057838106ca0f4c0fa81b500d615ac0bc8bff01d6339401281a3150d01ae057830107ea117c00f81f50d9601ac1f887190636291412281b707963c0c793842b16b606642e8867f0bce08340e040f582fe1bc2035c36506021c640fa8aad15a601ac0fa81b50636258c01240af87a60fd422f801f015e15ac1d2809108c102be057846081d70b441668aac815f02bc38c8f03148902be38c80c9148a174479340a58f4a364403780918e321cb2042c2190e4a078a03ec53b094501de15280ea80833bb407c401f803e2d1438c8b1c803f007c01ac6e50ca900965698aad15e603d4586401f849a00d40468091165a00947768a2f0ad6007c0ae855514ca164457e8eed145e0f24174808700820d5c1be8ae3075e0bcc03b80a5013604ac59085710dc61a0c33f8021031a1bd41c9807100fa096411f87890bfe1e4421180ae80ef0bcc7768a2f06ae05742aa8a6500ee026c0958137164101de17482a101fa086c066818b1dee2c92020c08705d228ac0208ae3042e021434280768083021c174815d0aaa2994515859115fa3bb451783c9075e0bcc1ae8041014a026c0958b210ae21b8c33a802102061a0c6e28077027e083c592830d1e160fea081c57106ba0bcc1368265052201f43c485ef0f2204fc057c3fb16490296174859105460414240404195fa0d7417983af010e0ba45158ac50aaa29941ed8695014a0894020823b067203f40d68793013604544f840a586ba0bcc174855514ca09b413285ed043618140c584a9164a0e84081401f806a0234048801f165900f61d78854803f18ac515802505d2021c00f837d042e01da00fc08705d2189430a855514ca164457e8eed145e15ac1e48ae30fce0bcc01e809b015e029414d812b164215c400f812f164a056c726412f85e6161c0a8869b1dee0fec06687930f2e040c3cf87cb093212a42328b170a72141c270407784de01dc132401f803e17ec2f6826882570ebc51b867b112900f617982e9010e18ac312855514ca164407e8105019a3bdc592818b0dd9009601e861502ba060401e8615004a2b8a073cded164900961e4815d02562c847768a2f01ce009404d810d1649) (ReplayFast.packedGroup 6 0x29940a48bff0d7900f6012803d003e2ad456f8af300b228940fd835f05a205ec000838105d2349a01ec03d08c2155443b403d80b2009400f817b07020d9400081d703ea00fc025847d08c100d62c5862b031600d429484f509e6108c23440358b16107c27c8551097206341fe4025806a00945968ac503aa2b8c00f817b0fea075c1ed8059145e1fc408c82bf01cd009602f801f02f61fd400083c908c21c6404883ed0b2237b40818af314fa142c37885710af2225c0128671028200f202fc01f00020f2423087190122040c57980dd0ae215e444b404b82f605040258ce3147e289200fc001001a023400f800105d62c6c0ed400d816e18bc00640599dda0002025c141112e338a01fc313002a048201ec52719e500de0538476804b037c0f24001806e000401281eb165100de000802503b62ca200bc45901f500362ba839c800300040f581db0003003402c8000801b00040bd801f0096009400b8afd158a0034000817b003e299401b863b0c7a2cb42c8815908b2129c2498b25091a03342c381510d36105c0f180850eb22c84393813309c6141c58b4037804a299400b8afd15322b14006800102f6007c32a808707aa0b3c4c78a2f076605645928037019a028201bc4a7078a00dc09e8b20806f15d410c87c90b2211642538771092603fc07b809b1e0e254200bc00d002e0002006c0250c5a003401b8000801b00040bd801f009600943168025158a299454c8ae3000205ec00f800d15c62bf417983db04e6263c51783b303661b2c2c884a70fce00fc59280651642047c2b3867b007a1e243c787990f7614ec261403f85e60f6c2c381511dee1a6c1fd80cd0f261e5c34989770f9601f2006cded0002009459283ed02f6007c4c78a2f0b221164253800d164204fc0b280db094e11642c885750d96190407e838d0ab212dc084400d821a026c0be4001800203a40128ac500de2b8c0338afd00be00044f28a9901be0e5403c8b25001a05a401f8b1d0aea041201fca99145e0ecc0ca803f0ad61ddc0e881cb0f7a196203cc395028e2cb4562863d0b0a1a743b087fd0ffe1dc4393850916421e1c0858161145e00fc58e406f800203a4012806715fa0bcc4f2835b15320eb402f8b2d07b21b240008ac5059e09cc31e88ab164a163c0378b1d0aea263c51781b30efa03340f38169020901be54c8273059e1b2430d829d153228bc0ca81b31d91019e2e1800080bf1554000403f8766393a000c65519ca00940338a990002279450b83cb007e2b140bb833f04e629944f28afd02920f5c50b81b50af22c9400a85870a16017c571810b020e149c2788d1109521084076405f875a0bcc02f4067804a27940008067142d017e34d814d0a160b6c3c987970e3e1f2c29d84e080a703443fd404b8aaa055a000c00100c219542aa80018096009454c800100a60dec098873880a7012c01280528097017c0258001004a29941bd81310e75017e025800100de1ca4012817b003e195402f815b15fa02d4592406f8002012c684817b003e009425383c506fa005c57e86ff165a0564592818916421a1c09d813d00fe035c06d825a802f05ec00f80170ca9012e0008025009629941df806f1b6e2952037c3bf14b20b3c1bf82ed1a4e3ba41ae8a5c80b3195401bc17b006e007a025c00103b605ec01286cb003e2b8c4c78a2f00b22bf4025865480b30c2c0a78b2100ca2c92025c17b003e0fb42c885750096045c378404b894e3c02000c04b0e720004025873a80031bfc02c808f05ca01e4025806f0d96282c588814906c6024c7848a49076604b45aa87870c2a0004015841081272c441b182e5168e186c000816f14920ecc0aa82070ad6027c096874f16ba2d543db85710f0e12cc26384a50c6a115c79d84650a36127459d408f8dfe012c02c806f00f2023c4be8ad7162205241b180931e1229241d9812d0f7a2d52049c36302922d1c0678a490af2042c4c4810716aa045406d851303120c145ae857d084a0bc40498f0280df016403c83290dfe016403c836d05ea0f841df804b0d96282c56b82cf04e60f7416c8a490766033c5a3857500de1d243b7803316aa1a1c3c3831f0c2a3be2037cad71b220ad403780cd16ba034c183810480f3076c02cc0250c5a012e012804b00b22a6452789c705260f9c51087bd154a046c03c8a9107ae05240c48aa90b1a1bc434a8363070501e61e284c080b3012c03c80a501460f140728ce505821b741768058814701e41428079014a028c02540bd8a1610b2051c3e7078a164451a80e50de2190436e82a50c6901e6052804b004a299405e8ac500f200dc58e4079804a186c14c802513ca2bf403c8b250c92038417180a280f305242858189036201e459087570a7214b4109879f022102f60128a6513ca029457e814900961b2c2c880bd02b22c9400a850b031201e459084af17ae284205ec02513ca2bf40a483d7163a033c517833f016a2c9409c8b210aca144c4c48115060a066c29887450f7e3c8479340b583121ef459040a580960f1426080a5004a29944f2804b078a00dc0ac80b5158a2c9451783db00de1d5c3a58033024a2c82052c025163a009405a80a5145d02d602583c50af2040a057c3070f6a05ca025c02501d6012c01280af03b627945328119016a00dc56240b58aea1b2c1ed859108b2129c1b482bf02a6)) (q (ReplayFast.packedGroup 6 0x340c6a281490296194c584404786020d4c00340458f7a1c4c0ad807e80731c5c1a140338b461694035402d87c61d42013c30101d2001a011c00b000e008c25d802d07ce009c0f98023095a196c219402d8046004a013c4d30047111c4a9820103ee1cc402c802f14c5001e002800b000e008c25d83e7077212b43de856909a61c5c4ee818913f5008e00383b9037a001402b800b000e009c25f81c909b6008c0a5802d0ade0f9c36681c9002a2f5c2c88459146a191432080770de100b61f383db046e0be416240278016001426d8015000e008c0a585050f7a0ffa011c26308761ef426d8527002a1414681814d00371c5c52f400788f6001c009c71b0915001e003803900c5001e23d82050016009c1e2800509b6015c00d83db00920bd41f6801305de0dbc01685710f0e1a1c09d8047000e0c7c11e8689069a008c060817f0c1a070c3f2402d86de0fb417a84db0e26149c60387e5006600b40a380c51bde0c7474a8255047a0d3434a80c10cc2184430685a113f500b61b78d371a0613a411e82470492346c6558d45005a057c022403386de136c0a58d03018a37bc0ba82531d29004e02483c50026049c02681250092004c093804d0aea14141f683c50d96136c2938033180e1f946df81170c4602bc37740498f7a136c00a87130a4e340c0a581510e362762019c4db0e26149c1da8d030296049a00dc00b0019004e1f682f5078a136c1da8bfb0ae21e1c3f2860d044e09fc66b8013003605cc019817f022e01441a0804880670bd41b7834e804f0f14002800b036e15e40068f271e061a14340803307da1f9474b860d004e069418c81788067136c3de85270e260054681814b0065018e01782c2806705441a4871d13b1003638b822a800b00cc031800b000a10c40f981f7001a01ec21881f703e600341bd8f170262013a006ca01136600341498274800b002c031803300da0b741758b1b000900363888a02800b0014037800505ba0bac3ed8078800b0fd4006845f000a1c5c500400d85ba3bb4006804d13e501b602b800b00c600cc036807108be0fd40028a01138a1c140678711140a26cc1498a0280f73b2c1f3839e80f31c441fc40719e2a09d2036c063006601b41d5406f8e1a2d7a036c2210aea0a2413a403380c600cc22f80191a12133422f8f15003100ce019806300da3b2c1f382431d960f9c03c84be80db067403d84cc806701c4031801900fa3c2401981f303ee006425d858d041200aa019c06300e201f402b83b907b600cc00c84a708b2162c25f86cb0aea04dc03740338b16006478483e7041237b4256806d046e143c019406d87ce1b34253856f039e37d4077840680671c34015806d0236160c0cb81490eae1d64182874b0e8e0d5c01982eb080501fe28b84ba80fb018c266801900f71634104843c80e3018c005807080f3129c22c81130aea01bc06d80a708e901c619583450b1a082421d406380ae002c20c8717045610dc38d83db040a09343de8b230aba14340318a3103e601e400c82c3081a01ec0aa807104f901ee2c187490e9636443e981e103be167406681470936099c58c4079849a0564102407187820a04143831680df162c365857502460572031cf170696006202bc05700de018c78a809c80df018c23882e7013a0a4c142804c80c71c6c09a405986961fc202bc717156d002e02b85550015014e38b89708017014c02c800b07761c6c031405380b2002c38d896d00de014c4b9871112e101be380897480b3002c02c80678e2e275a02cc05900ae1654005871b009a018c104805f8e1a017a031c71715c9017e38b8af880b3015c005871b049e188424440578016016a012c593077a03cc0618598801700941f98069001600941f98ecb086d012e38b8a30801700942aa800a806707f4287811b0066066c1b18a9480170094141800a808f087c264402b8e2e0352005c0250e360b742ca83f305de11242f0802b001613643ee80c7009a330404589e080171124177800b0fba0ed43de824c80570c9c22482ef07e61b340dc80190056011c3a187dd1a5613ac79440478b2a0fcc36681b900320a2c21784590aee03c42ac84ed00a90096012871b0e4211ca012c0470e36088c1e28024808f0f9450f4025804a02c426f4043816212ea01ac0d90f3900963218204803b06e436683f3019601543fd801d064d007e000824c803b025c1a340018002003400e8061003a155432a401d804a07ac32a8001004a007c1e082e9042e0f246df86dd008e01c429f85470d02110437986f10be6007200fc01f02f60004012804b1dda1fc43de8625006a0164021840d02f61fc400a805f16421c645a8403580020ba401282170096007c0bd83c90c4a18ac02c8035002a11bc2c6818b042a0c94213839105ee018c2ec805704d100d600f817b006a149c02f8d030a162d3a01ac0010c4a007c0bd803480bf05ec2938d030a0210b202cc1470002012c00f817b006a0c4a025c0250002098432a802500f6000201fc5470a9e03d4080403d82f602f2012c1db0caa00945158000804b1954012803d158a2c7402c801f00022bf45948a2f0ad605ec1c0803f0aaa285a01fcae3145e04641d782f307aa0d6c1e481c706161d243a68b210f221e342b886ff05b60aa45968b250cea12cc37186250c56062c01f80bb028e133c27d81a8807f) (q (ReplayFast.packedGroup 6 0x4c458800880370034009400f8012004c007800d06ae1c8c009400f80260e1400a801d001e008c00287bd0062098c013400f870a001400a8029003a00bc00983bf029e00e41ba800f055e008200ac01d0eb601cc00886ff002a0f9c765800c801f006c0078eda803b004c00e8379001900761f2801d0fbe001a012c0cf19ca006a005c1d702f6002c03940118066004401680250067006401b401f8e16007a012c1eb006d007e37b801e801f0b84176801a8017007400380370dfe0a4c00a4009806e1bfc00a400387ca01a400182ab000b0074003400380c2002c01e8a1304a2001401f83bd004a164c18180030399001601e806100160f941de8005001202e402c81e8800b0f941de840507ca38ec1de83e5007a003c0548061070a002c05f800501d21fa401d839700ba3a1400384290252156c01c801b008200c41ea82710a0200cc1bc8022807f00f4030800b07ca0ef400480f31cf20a9c0f4400f83a6003c29f85e0807b0f9471d80610016059c0b587eb00c2002c0b3816b015600141cb8083008a2a242148e490a4e00f40ba836d008600fc3478cbb030e33ea022c16b01c60514006400f839a074c0d0800e80070f942cc800303d1010e293803d007e1022020c3e5077a06dc020859903d2043c00183a30a8a3a12020c3e5077a14fc2a681bb1d090016002808c807f00143b64039800a25e201bc005134100d60028990806300144cc402f800a2532016c00515e500ae002895c8053001449e4021800a249a00fc00516cd0066002801e800300140004013800a00644bf400b802600a40108013004600ac3878f15001500a6002802880570014009802980463c5c4d14027800a25340c48978804700144b74021800a1bdc4d2401d800a1c2c4d0401b800a25a2009c0130033001438c89a0802f00145b44015800a2692009c00b00230c04006c00503b5002e002897e800f268c002c013002e0034002800b002a3c54003400b800a0ee4008877500150016008800500a500460088017800a1332008c0110027001421b401186020014008800d077e0b7400e401187ce25141f3800d007e0efc36680110026005c2bc8f271e06363c6dc80310746183442c8094802f001438b802880270efc0028375052601ca008c00d000a004414989b88023003400282890ae200441c28ded000a1c5c4cd830b12f5004600287170306266a006c43d000b006400680050022017c02d82931a12019c02382090b1a008a008c00d1a12004425f804309760efc78485750982013c36f8017075e064c08c867505e60d6c1db4011801a0bb41c7800d05da0f9c6e18d090026006c256802b0b1a00e40c986f105e60d6c3a486950f22087421d8011064e0b9c0a382c8800b0014172802080471c5c5784021805a001200dc4bf1bda004a00bc3210e0a0cc2009c70d00320e9a006c2050e36003400c871700420b2c002400d8032106c6f6801b0046009c00b800d0b0600bc00987170a2e0b1c105838a805f009c00d80230032106c6f686cd0e2e0b1c1c5830b00ca015a00bc24d0036006420d8055002e18a4311818a804f006c4c7824c8047006420d824d131e1c5c163806b033e014200dc019083637b42c6824d005e067c00d80410e2e0b1c1c5830b00ae15c425980b30a3a080c36f867f008a0cba00dc00d005e09340f980410095006600c801b00923b9425f40218e362b9200dcce500331c5c00d8027009e00d425d802300b600642b184ab03de01841a2401b8032006c1198019006a008c01384ad00560b9c02f856303de124200dc03500460064013801b00be018c033401b806a006401384db009a01d4036803703260464010874d0e8e13bc00d403789a600dc13d406d809a10cc031c285008d01362568039005600860fe8563004100de0f9814e806b342400cc7170e360062010c50500c5006600c804d004611ec013857f13ce2b945188ac70a0a011c2b182d503de018c24c8a6715fe01240dc8575004e28c42ca8055019600d4352811703061b6c02b8021006e12dc79c406b8fda07f41008a30809b1c6c38b804900da2bfc0138a31003211ec2bf83ed0a06164406486f10b4616940378ae50306015c16f82b1022e2c7c044804d163201ac54d406f86e20bd41e280ad0d0a132a036c01908f601b453381b10eb21c9c0a8857f0d3629840a7811d00ad0066013806f0e3a1c240ff81f900321554526406f804e01bc0f9804a80df0034036c555009101ae2b1837280c705340d54027804e01ac784829300c6010a035c027131e00bc031c027131e0102013c0271e1211ea013c0271a1211ea02cc53f03a500be161802f0025015e38b8b2280a306fc0f98018809b0f242b88102805300a44d04049840a195201fc38d007d008e1808022800b0c04002402f88be00ba023c17b009901161918dbe80670ec404c4029929e07cc49f4019943207fc533401586020f9c098837b0cb6008c7728028800f0c04003801500323bcc0094019808e00542418062802b005400c8027839212b200cc0150602001c1e2804300320bd43c183f1007e1d7c00982f10099006600a804300320c04003802705e20cdc19d4027809a339425d40158602001c00a8ce5097d00560138301000e0f143de86e10aea00cc3118081008a011c0098205001a056c32385271a9206944b280150bda) (ReplayFast.packedGroup 2 0x110006006400689530006000400f86ff002d000e009800307c2006c1b6800707861012001c0050012001c2bc80390036004c0018da10f7a1154017802100620e140058188800f00dc385800f002600540148007002200242c68209006a0074012802a803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21242 : (runProg 6 (evenMask 217) (s21242,get4 s21242 0) p21242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h34 h60 h64 h80 h84 h98 h103 h112 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,(R Z5043 u120 120),Z796,Z796⟩,⟨(R Z1653 u80 80),(R (R (R Z6310 u34 34) u80 80) u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2628⟩,⟨⟨(R u84 Z179 84),(R Z4236 u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,(R Z5306 u112 112),Z1095,Z1095⟩,⟨(R u103 Z2010 103),Z6588,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2979⟩,⟨⟨Z402,(R (R Z4694 u112 112) u120 120),Z402,Z402⟩,⟨Z1307,Z5671,Z1307,Z1307⟩,⟨Z2246,(R Z7296 u80 80),Z2246,Z2246⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z570,(R (R Z4855 u8 8) u120 120),Z570,Z570⟩,⟨(R Z1462 u124 124),(R (R Z5992 u34 34) u98 98),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2385 45),(R (R Z7750 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4032 u8 8) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z5097 u112 112),Z928,Z928⟩,⟨(R u103 Z1798 103),Z6394,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2760⟩,⟨⟨(R Z270 u8 8),Z4362,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1144,(R Z5476 u112 112),Z1144,Z1144⟩,⟨Z2047,Z6757,Z2047,Z2047⟩,Z3038⟩,⟨⟨Z486,(R Z4740 u8 8),Z486,Z486⟩,⟨Z1356,(R Z5733 u112 112),Z1356,Z1356⟩,⟨Z2283,(R Z7411 u80 80),Z2283,Z2283⟩,Z3318⟩,⟨⟨Z594,(R (R (R Z4894 u8 8) u112 112) u120 120),Z594,Z594⟩,⟨(R u93 Z1497 93),Z6066,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2497 49),Z3596⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,⟨(R u84 Z1018 84),(R Z5174 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1850,Z6458,Z1850,Z1850⟩,(R u103 Z2827 103)⟩,⟨⟨Z294,(R Z4452 u112 112),Z294,Z294⟩,⟨Z1195,Z5531,Z1195,Z1195⟩,⟨Z2159,(R Z6934 u80 80),Z2159,Z2159⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z508,(R Z4766 u8 8),Z508,Z508⟩,⟨Z1395,Z5801,Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R Z7456 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩,⟨⟨Z682,(R Z4933 u120 120),Z682,Z682⟩,⟨(R u93 Z1531 93),Z6156,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2523 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4170 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z5258,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1940,(R (R Z6538 u34 34) u98 98),Z1940,Z1940⟩,Z2856⟩,⟨⟨(R u103 Z336 103),(R Z4540 u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1232 84),Z5597,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2212,(R Z7190 u80 80),Z2212,Z2212⟩,(R Z3208 u128 128)⟩,⟨⟨Z546,(R Z4811 u8 8),Z546,Z546⟩,⟨(R u60 Z1420 60),(R Z5859 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),(R (R Z7646 u34 34) u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨Z748,Z5003,Z748,Z748⟩,⟨(R u93 Z1580 93),Z6248,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2587 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5049 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6326 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u113 Z2708 113)⟩,⟨⟨Z185,Z4250,Z185,Z185⟩,⟨Z1111,(R Z5427 u120 120),Z1111,Z1111⟩,⟨(R u103 Z2015 103),Z6606,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2992⟩,⟨⟨(R u65 Z434 65),(R Z4706 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5694 u120 120),Z1323,Z1323⟩,⟨Z2251,Z7323,Z2251,Z2251⟩,(R u64 Z3274 64)⟩,⟨⟨Z577,(R (R Z4863 u8 8) u112 112),Z577,Z577⟩,⟨(R u93 Z1485 93),Z6008,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z7819,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z5137,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R (R Z6412 u34 34) u98 98),Z1818,Z1818⟩,Z2777⟩,⟨⟨Z281,Z4382,Z281,Z281⟩,⟨Z1154,(R Z5494 u112 112),Z1154,Z1154⟩,⟨(R u103 Z2063 103),(R Z6782 u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3045⟩,⟨⟨Z492,(R (R Z4747 u8 8) u120 120),Z492,Z492⟩,⟨Z1360,(R (R Z5743 u112 112) u120 120),Z1360,Z1360⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z7424 u34 34) u80 80) u98 98),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3337⟩,⟨⟨Z607,(R (R Z4900 u8 8) u120 120),Z607,Z607⟩,⟨(R u29 Z1502 29),Z6082,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2509 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1022 84),(R Z5186 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1861,Z6470,Z1861,Z1861⟩,(R u103 Z2833 103)⟩,⟨⟨Z298,Z4464,Z298,Z298⟩,⟨Z1199,Z5541,Z1199,Z1199⟩,⟨Z2174,(R (R Z6992 u34 34) u98 98),Z2174,Z2174⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z518,(R Z4773 u8 8),Z518,Z518⟩,⟨Z1406,(R Z5812 u120 120),Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R Z7470 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨Z695,(R Z4962 u120 120),Z695,Z695⟩,⟨(R u93 Z1535 93),Z6182,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2531 49),Z3718⟩⟩,⟨⟨⟨Z139,Z4182,Z139,Z139⟩,⟨(R u84 Z1038 84),Z5266,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1950 u34 34),(R (R Z6548 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z346 103),Z4556,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1239 84),(R Z5621 u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2224,(R Z7197 u80 80),Z2224,Z2224⟩,Z3237⟩,⟨⟨Z551,(R (R Z4821 u8 8) u112 112),Z551,Z551⟩,⟨(R u60 Z1429 60),(R Z5868 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),(R (R Z7688 u34 34) u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3503⟩,⟨⟨(R Z773 u80 80),Z5010,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6258,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),Z5062,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z5449 u112 112),Z1127,Z1127⟩,⟨(R u103 Z2026 103),Z6638,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z4718 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5701 u112 112),Z1337,Z1337⟩,⟨(R u60 Z2256 60),Z7346,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u64 Z3278 64)⟩,⟨⟨Z581,(R (R Z4871 u8 8) u112 112),Z581,Z581⟩,⟨(R u93 Z1489 93),Z6030,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R Z5144 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1826,Z6422,Z1826,Z1826⟩,(R Z2781 u120 120)⟩,⟨⟨Z286,(R Z4405 u120 120),Z286,Z286⟩,⟨Z1165,(R Z5504 u120 120),Z1165,Z1165⟩,⟨(R u45 Z2084 45),Z6826,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3049 u124 124)⟩,⟨⟨Z500,(R Z4753 u8 8),Z500,Z500⟩,⟨Z1374,(R Z5749 u120 120),Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R Z7431 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3357⟩,⟨⟨Z618,Z4912,Z618,Z618⟩,⟨(R u29 Z1507 29),Z6114,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2513 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1026 84),(R Z5218 u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1866 u98 98),(R (R Z6496 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2844⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4506,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1210,(R Z5568 u120 120),Z1210,Z1210⟩,⟨(R Z2184 u98 98),(R Z7038 u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,(R Z4783 u8 8),Z531,Z531⟩,⟨Z1410,(R (R Z5843 u112 112) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z7524 u34 34) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨(R Z720 u80 80),Z4979,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z6210,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3758⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4198,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1042,Z5276,Z1042,Z1042⟩,⟨Z1970,(R (R Z6560 u34 34) u98 98),Z1970,Z1970⟩,(R u113 Z2934 113)⟩,⟨⟨Z383,(R Z4608 u120 120),Z383,Z383⟩,⟨Z1254,(R Z5639 u120 120),Z1254,Z1254⟩,⟨Z2237,Z7235,Z2237,Z2237⟩,(R Z3260 u128 128)⟩,⟨⟨Z559,(R (R Z4834 u8 8) u120 120),Z559,Z559⟩,⟨Z1442,Z5954,Z1442,Z1442⟩,⟨(R u109 Z2361 109),Z7712,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528⟩,⟨⟨Z780,Z5020,Z780,Z780⟩,⟨(R u93 Z1594 93),Z6278,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2605 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4008 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),(R Z5069 u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1788 u39 39),Z6374,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2749⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1139,(R Z5459 u112 112),Z1139,Z1139⟩,⟨Z2030,Z6696,Z2030,Z2030⟩,(R u60 Z3006 60)⟩,⟨⟨Z471,(R Z4733 u8 8),Z471,Z471⟩,⟨Z1349,(R Z5713 u120 120),Z1349,Z1349⟩,⟨(R u60 Z2262 60),(R Z7399 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z585,(R (R Z4884 u8 8) u112 112),Z585,Z585⟩,⟨(R u93 Z1493 93),Z6050,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2453,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R Z5161 u120 120),Z980,Z980⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,(R Z2786 u120 120)⟩,⟨⟨Z290,Z4418,Z290,Z290⟩,⟨Z1172,Z5521,Z1172,Z1172⟩,⟨(R u109 Z2121 109),(R (R Z6842 u34 34) u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z504,(R Z4758 u8 8),Z504,Z504⟩,⟨Z1382,(R Z5781 u112 112),Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R (R (R Z7444 u34 34) u80 80) u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4926,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6138,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2517 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),(R Z5242 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6520,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u64 Z2849 64)⟩,⟨⟨Z331,Z4528,Z331,Z331⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5582 u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2188 u98 98),(R (R Z7130 u34 34) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3202⟩,⟨⟨Z541,(R Z4803 u8 8),Z541,Z541⟩,⟨Z1414,(R Z5849 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z7633 u34 34) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨Z729,Z4991,Z729,Z729⟩,⟨(R u29 Z1566 29),Z6242,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2576 49),Z3794⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4218,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1077 93),(R Z5299 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z6574,Z1974,Z1974⟩,(R u60 Z2959 60)⟩,⟨⟨Z395,(R Z4660 u120 120),Z395,Z395⟩,⟨(R u93 Z1287 93),(R Z5648 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z7272,Z2241,Z2241⟩,(R u64 Z3266 64)⟩,⟨⟨Z563,(R (R Z4844 u8 8) u112 112),Z563,Z563⟩,⟨(R u84 Z1450 84),Z5982,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2365 109),(R (R Z7741 u34 34) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3536⟩,⟨⟨Z787,Z5036,Z787,Z787⟩,⟨(R u64 Z1624 64),(R Z6298 u80 80),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2615 113),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5045,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u128 128),(R Z6314 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2651 u20 20)⟩,⟨⟨(R u84 Z181 84),(R Z4240 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1096,(R Z5308 u120 120),Z1096,Z1096⟩,⟨(R u103 Z2011 103),Z6590,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2989⟩,⟨⟨(R Z404 u80 80),(R (R Z4696 u112 112) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1315,(R Z5676 u120 120),Z1315,Z1315⟩,⟨(R u60 Z2248 60),(R Z7300 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z571,(R Z4858 u8 8),Z571,Z571⟩,⟨(R u29 Z1469 29),Z5996,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z7752 u34 34) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4034 u8 8) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R Z5111 u120 120),Z934,Z934⟩,⟨(R u103 Z1808 103),Z6402,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2768⟩,⟨⟨Z275,Z4366,Z275,Z275⟩,⟨Z1145,Z5479,Z1145,Z1145⟩,⟨(R (R Z2053 u8 8) u39 39),Z6761,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3042⟩,⟨⟨Z488,(R Z4741 u8 8),Z488,Z488⟩,⟨Z1357,(R Z5734 u120 120),Z1357,Z1357⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7418 u80 80),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3319⟩,⟨⟨Z595,(R (R Z4896 u8 8) u112 112),Z595,Z595⟩,⟨(R u93 Z1499 93),Z6070,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2506 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4102 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),(R Z5179 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1852,Z6460,Z1852,Z1852⟩,Z2828⟩,⟨⟨Z295,(R Z4454 u120 120),Z295,Z295⟩,⟨Z1196,Z5533,Z1196,Z1196⟩,⟨(R Z2161 u34 34),(R Z6941 u80 80),(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z509,(R Z4767 u8 8),Z509,Z509⟩,⟨Z1396,(R Z5803 u120 120),Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z7461 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3432⟩,⟨⟨Z684,Z4955,Z684,Z684⟩,⟨(R u93 Z1532 93),Z6158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2524 49),Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4172 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1035 84),Z5259,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1947 u34 34),(R (R Z6542 u34 34) u98 98),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R u64 Z2858 64)⟩,⟨⟨(R u103 Z341 103),Z4546,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1233 84),(R Z5603 u112 112),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2214,(R Z7191 u80 80),Z2214,Z2214⟩,Z3209⟩,⟨⟨Z547,(R Z4815 u8 8),Z547,Z547⟩,⟨(R u60 Z1423 60),Z5862,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),Z7662,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩,⟨⟨Z750,Z5005,Z750,Z750⟩,⟨(R u93 Z1581 93),Z6252,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5050 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6330 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z186 84),Z4314,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,Z5434,Z1114,Z1114⟩,⟨(R u103 Z2022 103),Z6614,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z4708 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨(R u60 Z2252 60),Z7329,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z578,(R (R Z4864 u8 8) u120 120),Z578,Z578⟩,⟨(R u93 Z1486 93),Z6014,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7824,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4048 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z5138,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1823,Z6414,Z1823,Z1823⟩,Z2778⟩,⟨⟨Z282,Z4386,Z282,Z282⟩,⟨Z1155,(R Z5495 u120 120),Z1155,Z1155⟩,⟨Z2069,(R Z6786 u80 80),Z2069,Z2069⟩,(R Z3046 u124 124)⟩,⟨⟨Z497,(R Z4749 u8 8),Z497,Z497⟩,⟨Z1368,(R Z5745 u112 112),Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z7427 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨Z611,Z4904,Z611,Z611⟩,⟨(R u29 Z1503 29),Z6086,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2510 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),(R Z5188 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1862,Z6485,Z1862,Z1862⟩,(R Z2835 u120 120)⟩,⟨⟨Z299,Z4466,Z299,Z299⟩,⟨Z1201,(R Z5547 u120 120),Z1201,Z1201⟩,⟨Z2175,(R (R Z6994 u34 34) u98 98),Z2175,Z2175⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z519,(R Z4774 u8 8),Z519,Z519⟩,⟨Z1407,(R Z5813 u120 120),Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R Z7471 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z696,Z4968,Z696,Z696⟩,⟨(R u93 Z1536 93),(R (R Z6194 u34 34) u98 98),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2549 113),Z3719⟩⟩,⟨⟨⟨Z141,Z4186,Z141,Z141⟩,⟨(R u84 Z1039 84),Z5267,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1964,(R (R Z6550 u34 34) u98 98),Z1964,Z1964⟩,(R u113 Z2927 113)⟩,⟨⟨Z347,(R Z4576 u120 120),Z347,Z347⟩,⟨Z1241,(R Z5633 u112 112),Z1241,Z1241⟩,⟨Z2225,(R Z7199 u80 80),Z2225,Z2225⟩,Z3255⟩,⟨⟨Z555,(R (R Z4822 u8 8) u120 120),Z555,Z555⟩,⟨(R u60 Z1432 60),(R Z5871 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2338 45),(R (R Z7689 u34 34) u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3505⟩,⟨⟨(R Z774 u80 80),Z5011,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6262,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2602 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z5063,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6362 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2731⟩,⟨⟨(R u65 Z221 65),Z4328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R Z5450 u120 120),Z1128,Z1128⟩,⟨(R u103 Z2027 103),Z6658,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2998 u124 124)⟩,⟨⟨Z455,(R Z4720 u120 120),Z455,Z455⟩,⟨Z1343,(R Z5703 u120 120),Z1343,Z1343⟩,⟨(R u60 Z2258 60),(R (R Z7355 u34 34) u98 98),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u64 Z3279 64)⟩,⟨⟨Z582,(R (R Z4872 u8 8) u120 120),Z582,Z582⟩,⟨(R u93 Z1490 93),Z6038,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z5147,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1827,Z6426,Z1827,Z1827⟩,(R Z2782 u120 120)⟩,⟨⟨Z287,(R Z4407 u120 120),Z287,Z287⟩,⟨Z1167,(R Z5505 u120 120),Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6832,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z501,(R Z4754 u8 8),Z501,Z501⟩,⟨Z1375,Z5752,Z1375,Z1375⟩,⟨(R u45 Z2303 45),(R Z7432 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4915,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z6118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2514 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1027 84),Z5224,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1867 u98 98),Z6500,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u64 Z2845 64)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4510,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1216,(R (R Z5577 u112 112) u120 120),Z1216,Z1216⟩,⟨Z2185,Z7050,Z2185,Z2185⟩,Z3158⟩,⟨⟨Z533,(R Z4799 u8 8),Z533,Z533⟩,⟨Z1411,(R Z5845 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z7558,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩,⟨⟨(R Z721 u80 80),Z4980,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z6218,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2555 113),Z3759⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4202,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R Z5281 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u98 98),(R (R Z6562 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2942⟩,⟨⟨Z385,Z4618,Z385,Z385⟩,⟨(R u29 Z1255 29),(R (R Z5643 u112 112) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,Z7241,Z2238,Z2238⟩,(R Z3261 u128 128)⟩,⟨⟨Z560,(R Z4836 u8 8),Z560,Z560⟩,⟨(R u84 Z1444 84),Z5974,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2362 109),(R (R Z7733 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3530⟩,⟨⟨Z781,Z5023,Z781,Z781⟩,⟨(R u93 Z1595 93),Z6280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2612 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4012 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z5071,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,Z2750⟩,⟨⟨Z247,(R Z4350 u112 112),Z247,Z247⟩,⟨Z1140,(R Z5460 u120 120),Z1140,Z1140⟩,⟨Z2041,Z6704,Z2041,Z2041⟩,(R u60 Z3009 60)⟩,⟨⟨Z472,(R Z4734 u8 8),Z472,Z472⟩,⟨Z1353,Z5715,Z1353,Z1353⟩,⟨Z2270,(R Z7404 u80 80),Z2270,Z2270⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z588,(R (R Z4885 u8 8) u120 120),Z588,Z588⟩,⟨(R u93 Z1494 93),Z6054,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u64 Z2455 64),Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,Z5163,Z988,Z988⟩,⟨Z1837,Z6444,Z1837,Z1837⟩,Z2787⟩,⟨⟨Z291,Z4422,Z291,Z291⟩,⟨Z1184,Z5526,Z1184,Z1184⟩,⟨(R u109 Z2122 109),Z6866,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨Z505,(R Z4759 u8 8),Z505,Z505⟩,⟨Z1383,(R Z5782 u112 112),Z1383,Z1383⟩,⟨(R u45 Z2307 45),(R (R (R Z7446 u34 34) u80 80) u98 98),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4927,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2518 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),Z5249,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1905 109),Z6528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2850⟩,⟨⟨(R u103 Z333 103),(R Z4534 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5583 u120 120),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2189,Z7152,Z2189,Z2189⟩,(R Z3205 u128 128)⟩,⟨⟨Z542,(R Z4804 u8 8),Z542,Z542⟩,⟨Z1416,(R (R Z5853 u112 112) u120 120),Z1416,Z1416⟩,⟨Z2329,Z7640,Z2329,Z2329⟩,Z3465⟩,⟨⟨Z745,(R Z4997 u112 112),Z745,Z745⟩,⟨(R u29 Z1567 29),Z6244,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2577 49),Z3799⟩⟩,⟨⟨⟨Z174,Z4220,Z174,Z174⟩,⟨(R u93 Z1082 93),Z5302,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1975 u98 98),Z6578,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u60 Z2962 60)⟩,⟨⟨Z398,Z4666,Z398,Z398⟩,⟨(R u93 Z1292 93),(R Z5649 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,(R u64 Z3267 64)⟩,⟨⟨Z565,(R (R Z4845 u8 8) u120 120),Z565,Z565⟩,⟨Z1451,Z5984,Z1451,Z1451⟩,⟨(R Z2381 u112 112),(R (R Z7742 u34 34) u98 98),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3539⟩,⟨⟨Z789,(R Z5038 u120 120),Z789,Z789⟩,⟨(R u64 Z1625 64),(R Z6302 u80 80),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u113 Z2616 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3978 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5046,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6318 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u84 Z183 84),Z4246,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R Z5309 u120 120),Z1107,Z1107⟩,⟨(R u103 Z2012 103),Z6594,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2990⟩,⟨⟨(R Z405 u80 80),(R Z4702 u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1321,Z5692,Z1321,Z1321⟩,⟨Z2249,(R Z7302 u80 80),Z2249,Z2249⟩,(R u64 Z3272 64)⟩,⟨⟨Z573,(R Z4859 u8 8),Z573,Z573⟩,⟨(R u29 Z1483 29),Z5998,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z7800,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u8 8) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z5122 u112 112),Z936,Z936⟩,⟨(R u103 Z1809 103),Z6408,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2769⟩,⟨⟨Z276,Z4370,Z276,Z276⟩,⟨Z1147,(R Z5489 u112 112),Z1147,Z1147⟩,⟨(R u103 Z2057 103),Z6766,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3043⟩,⟨⟨Z489,(R Z4744 u8 8),Z489,Z489⟩,⟨Z1358,(R Z5738 u112 112),Z1358,Z1358⟩,⟨(R Z2290 u112 112),(R Z7419 u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3320⟩,⟨⟨Z599,(R (R Z4897 u8 8) u112 112),Z599,Z599⟩,⟨Z1500,Z6074,Z1500,Z1500⟩,(R u113 Z2507 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4104 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1020 84),(R (R Z5183 u112 112) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1853,Z6462,Z1853,Z1853⟩,(R u103 Z2830 103)⟩,⟨⟨Z296,(R Z4456 u120 120),Z296,Z296⟩,⟨Z1197,(R Z5537 u112 112),Z1197,Z1197⟩,⟨Z2165,Z6956,Z2165,Z2165⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z511,(R Z4769 u8 8),Z511,Z511⟩,⟨Z1400,(R (R Z5807 u112 112) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z7468 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3433⟩,⟨⟨Z693,Z4960,Z693,Z693⟩,⟨(R u93 Z1533 93),Z6162,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2526 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4174 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1036 84),(R Z5263 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1948,(R (R Z6544 u34 34) u98 98),Z1948,Z1948⟩,Z2859⟩,⟨⟨(R u103 Z344 103),Z4548,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1235,(R Z5604 u120 120),Z1235,Z1235⟩,⟨Z2215,(R Z7195 u80 80),Z2215,Z2215⟩,Z3211⟩,⟨⟨Z548,(R Z4816 u8 8),Z548,Z548⟩,⟨Z1425,(R (R Z5864 u112 112) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2334 45),Z7679,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨(R Z771 u80 80),(R Z5007 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6254 u34 34) u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2589 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5052 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R Z6334 u80 80),Z1659,Z1659⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z187 84),Z4316,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1117,(R Z5439 u120 120),Z1117,Z1117⟩,⟨(R u103 Z2024 103),Z6630,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z4714 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5698 u112 112) u120 120),Z1329,Z1329⟩,⟨(R u60 Z2254 60),Z7340,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z579,(R Z4866 u8 8),Z579,Z579⟩,⟨(R u93 Z1487 93),Z6016,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2420 109),Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z967 84),Z5139,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,Z2779⟩,⟨⟨Z284,Z4388,Z284,Z284⟩,⟨Z1158,(R (R Z5499 u112 112) u120 120),Z1158,Z1158⟩,⟨(R (R Z2082 u112 112) u120 120),Z6803,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z3047 u124 124)⟩,⟨⟨Z498,(R Z4750 u8 8),Z498,Z498⟩,⟨Z1369,(R Z5746 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R Z7429 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3352⟩,⟨⟨(R Z612 u80 80),Z4910,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z6106,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2511 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1024 84),(R Z5189 u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1864,Z6488,Z1864,Z1864⟩,Z2841⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨Z1203,(R Z5555 u120 120),Z1203,Z1203⟩,⟨Z2178,Z7016,Z2178,Z2178⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z522,(R (R Z4779 u8 8) u112 112),Z522,Z522⟩,⟨Z1408,Z5816,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z7509,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩,⟨⟨(R Z718 u80 80),(R Z4974 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z6196 u34 34) u98 98),Z1553,Z1553⟩,(R u113 Z2550 113),Z3722⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4194,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),(R Z5272 u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1965,(R (R Z6554 u34 34) u98 98),Z1965,Z1965⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,Z4584,Z380,Z380⟩,⟨(R u84 Z1244 84),(R Z5634 u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2231,Z7212,Z2231,Z2231⟩,(R Z3258 u128 128)⟩,⟨⟨Z556,(R Z4827 u8 8),Z556,Z556⟩,⟨Z1440,Z5907,Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R (R Z7690 u34 34) u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩,⟨⟨Z776,(R Z5016 u112 112),Z776,Z776⟩,⟨(R u93 Z1592 93),Z6266,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2603 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z5064,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734⟩,⟨⟨(R u65 Z226 65),Z4330,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5452,Z1131,Z1131⟩,⟨(R u103 Z2028 103),Z6666,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2999⟩,⟨⟨Z459,Z4730,Z459,Z459⟩,⟨Z1347,(R Z5704 u120 120),Z1347,Z1347⟩,⟨(R u60 Z2259 60),(R (R Z7360 u34 34) u98 98),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u64 Z3280 64)⟩,⟨⟨Z583,(R Z4874 u8 8),Z583,Z583⟩,⟨(R u93 Z1491 93),(R Z6042 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2424 109),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),(R Z5152 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,(R Z2783 u120 120)⟩,⟨⟨Z288,(R Z4408 u120 120),Z288,Z288⟩,⟨Z1169,(R Z5516 u112 112),Z1169,Z1169⟩,⟨(R u109 Z2115 109),(R (R Z6839 u34 34) u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3051⟩,⟨⟨Z502,(R Z4756 u8 8),Z502,Z502⟩,⟨Z1380,(R Z5757 u120 120),Z1380,Z1380⟩,⟨(R u45 Z2304 45),(R (R (R Z7434 u34 34) u80 80) u98 98),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4916 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z6130 u34 34) u98 98),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),(R Z5230 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1870 u98 98),Z6502,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2846⟩,⟨⟨Z328,Z4512,Z328,Z328⟩,⟨(R Z1223 u20 20),(R Z5579 u112 112),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2186 u98 98),Z7065,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u64 Z3169 64)⟩,⟨⟨Z536,(R Z4800 u8 8),Z536,Z536⟩,⟨Z1412,(R Z5846 u112 112),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z7575,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨Z722,(R Z4986 u112 112),Z722,Z722⟩,⟨(R u29 Z1564 29),Z6222,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2557 113),Z3763⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4206,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),(R Z5294 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u98 98),(R (R Z6564 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2946⟩,⟨⟨Z386,(R Z4654 u112 112),Z386,Z386⟩,⟨(R u93 Z1281 93),(R Z5645 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R (R Z7250 u34 34) u98 98),Z2239,Z2239⟩,Z3263⟩,⟨⟨Z561,(R Z4837 u8 8),Z561,Z561⟩,⟨Z1445,Z5978,Z1445,Z1445⟩,⟨(R u109 Z2363 109),(R (R Z7734 u34 34) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3531⟩,⟨⟨Z783,(R Z5024 u112 112),Z783,Z783⟩,⟨Z1606,Z6288,Z1606,Z1606⟩,(R u113 Z2613 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4016 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z5072,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1791 u39 39),Z6382,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2754⟩,⟨⟨Z257,(R Z4354 u120 120),Z257,Z257⟩,⟨Z1142,(R Z5469 u120 120),Z1142,Z1142⟩,⟨Z2042,(R Z6749 u80 80),Z2042,Z2042⟩,Z3018⟩,⟨⟨Z475,(R Z4736 u8 8),Z475,Z475⟩,⟨Z1354,(R Z5720 u112 112),Z1354,Z1354⟩,⟨Z2272,(R Z7406 u80 80),Z2272,Z2272⟩,(R u64 Z3284 64)⟩,⟨⟨Z591,(R (R Z4889 u8 8) u112 112),Z591,Z591⟩,⟨(R u93 Z1495 93),Z6058,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2457,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),Z5164,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1838,Z6452,Z1838,Z1838⟩,Z2796⟩,⟨⟨Z292,Z4442,Z292,Z292⟩,⟨Z1190,(R Z5528 u120 120),Z1190,Z1190⟩,⟨Z2133,(R Z6902 u80 80),Z2133,Z2133⟩,(R u60 Z3066 60)⟩,⟨⟨Z506,(R (R Z4763 u8 8) u112 112),Z506,Z506⟩,⟨Z1389,(R Z5785 u120 120),Z1389,Z1389⟩,⟨(R u45 Z2308 45),(R (R (R Z7447 u34 34) u80 80) u98 98),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4928,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6146,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2519 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1032 84),(R Z5253 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6534 u34 34) u98 98),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2853⟩,⟨⟨Z334,(R Z4536 u112 112),Z334,Z334⟩,⟨Z1229,Z5587,Z1229,Z1229⟩,⟨Z2198,(R Z7188 u80 80),Z2198,Z2198⟩,(R Z3206 u128 128)⟩,⟨⟨Z544,(R (R Z4808 u8 8) u112 112),Z544,Z544⟩,⟨(R u60 Z1417 60),(R Z5856 u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),(R (R Z7643 u34 34) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨Z746,(R Z4998 u120 120),Z746,Z746⟩,⟨(R u29 Z1568 29),Z6246,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3800⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4228,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R (R Z5303 u112 112) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u98 98),Z6580,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2965⟩,⟨⟨(R Z400 u80 80),Z4670,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),(R Z5658 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z7280,Z2243,Z2243⟩,(R u64 Z3268 64)⟩,⟨⟨Z566,(R Z4849 u8 8),Z566,Z566⟩,⟨(R u84 Z1453 84),Z5986,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2382,(R (R Z7748 u34 34) u98 98),Z2382,Z2382⟩,Z3540⟩,⟨⟨Z790,Z5041,Z790,Z790⟩,⟨(R u64 Z1626 64),(R Z6306 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u113 Z2617 113),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5047 u112 112) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6322 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 Z184 84),Z4248,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,(R Z5426 u112 112),Z1108,Z1108⟩,⟨(R u103 Z2013 103),Z6596,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2991⟩,⟨⟨(R u1 Z408 1),(R Z4704 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5693 u112 112),Z1322,Z1322⟩,⟨(R u60 Z2250 60),(R Z7305 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u64 Z3273 64)⟩,⟨⟨Z576,(R Z4862 u8 8),Z576,Z576⟩,⟨(R u93 Z1484 93),Z6002,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z7818,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3550⟩⟩,⟨⟨⟨Z35,(R Z4042 u8 8),Z35,Z35⟩,⟨(R Z957 u20 20),(R Z5134 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,(R (R Z6410 u34 34) u98 98),Z1815,Z1815⟩,Z2770⟩,⟨⟨Z277,Z4374,Z277,Z277⟩,⟨Z1148,(R Z5490 u120 120),Z1148,Z1148⟩,⟨(R u103 Z2060 103),Z6770,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3044⟩,⟨⟨Z491,(R (R Z4746 u8 8) u112 112),Z491,Z491⟩,⟨Z1359,(R Z5739 u120 120),Z1359,Z1359⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7423 u80 80),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3333⟩,⟨⟨Z605,(R (R Z4899 u8 8) u120 120),Z605,Z605⟩,⟨(R u29 Z1501 29),Z6078,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2508 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4106 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1021 84),(R Z5185 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1854,Z6466,Z1854,Z1854⟩,Z2831⟩,⟨⟨Z297,Z4462,Z297,Z297⟩,⟨Z1198,(R Z5538 u120 120),Z1198,Z1198⟩,⟨Z2166,Z6979,Z2166,Z2166⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z512,(R Z4770 u8 8),Z512,Z512⟩,⟨Z1402,(R Z5810 u112 112),Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R Z7469 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨Z694,(R Z4961 u112 112),Z694,Z694⟩,⟨(R u93 Z1534 93),Z6178,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2529 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4176 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),(R Z5264 u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1949 u34 34),(R (R Z6546 u34 34) u98 98),(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u64 Z2860 64)⟩,⟨⟨(R u103 Z345 103),Z4552,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1238 84),Z5606,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2223,(R Z7196 u80 80),Z2223,Z2223⟩,(R u64 Z3216 64)⟩,⟨⟨Z550,(R Z4820 u8 8),Z550,Z550⟩,⟨(R u60 Z1426 60),(R (R Z5865 u112 112) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2336 45),Z7685,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3501⟩,⟨⟨(R Z772 u80 80),(R Z5008 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z6256 u34 34) u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2590 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R Z5053 u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6338 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113)⟩,⟨⟨Z189,Z4318,Z189,Z189⟩,⟨Z1119,Z5441,Z1119,Z1119⟩,⟨(R u103 Z2025 103),Z6632,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4716 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R Z5700 u112 112),Z1330,Z1330⟩,⟨Z2255,Z7341,Z2255,Z2255⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z580,(R Z4867 u8 8),Z580,Z580⟩,⟨(R u93 Z1488 93),Z6024,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2421 109),Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z968 84),(R Z5143 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,Z6418,Z1825,Z1825⟩,Z2780⟩,⟨⟨Z285,(R Z4402 u112 112),Z285,Z285⟩,⟨Z1160,(R Z5502 u112 112),Z1160,Z1160⟩,⟨Z2083,Z6809,Z2083,Z2083⟩,(R Z3048 u124 124)⟩,⟨⟨Z499,(R Z4751 u8 8),Z499,Z499⟩,⟨Z1370,(R Z5748 u120 120),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z7430 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3353⟩,⟨⟨(R Z617 u80 80),Z4911,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6110 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2512 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1025 84),(R Z5217 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1865 u98 98),(R (R Z6494 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u64 Z2842 64)⟩,⟨⟨(R Z321 u8 8),(R Z4494 u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1205,(R Z5567 u112 112),Z1205,Z1205⟩,⟨(R Z2183 u98 98),Z7028,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z524,(R (R Z4780 u8 8) u120 120),Z524,Z524⟩,⟨Z1409,(R Z5838 u112 112),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R Z7523 u34 34) u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨(R Z719 u80 80),(R Z4975 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z6202,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3756⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4196,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1041 84),(R Z5273 u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1966,(R (R Z6558 u34 34) u98 98),Z1966,Z1966⟩,(R u113 Z2933 113)⟩,⟨⟨Z382,Z4588,Z382,Z382⟩,⟨(R Z1251 u120 120),(R Z5638 u112 112),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2236,Z7224,Z2236,Z2236⟩,(R Z3259 u128 128)⟩,⟨⟨Z557,(R (R Z4833 u8 8) u112 112),Z557,Z557⟩,⟨(R u84 Z1441 84),(R (R Z5915 u34 34) u98 98),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2360 109),(R (R Z7691 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3527⟩,⟨⟨Z778,(R Z5017 u120 120),Z778,Z778⟩,⟨(R u93 Z1593 93),Z6270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),(R Z5068 u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,Z2748⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,Z5453,Z1137,Z1137⟩,⟨(R u103 Z2029 103),Z6668,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3005 60)⟩,⟨⟨Z465,Z4732,Z465,Z465⟩,⟨Z1348,(R Z5712 u112 112),Z1348,Z1348⟩,⟨(R u60 Z2261 60),Z7377,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z584,(R Z4875 u8 8),Z584,Z584⟩,⟨(R u93 Z1492 93),Z6046,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u64 Z2452 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R Z5153 u120 120),Z979,Z979⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,(R Z2784 u120 120)⟩,⟨⟨Z289,Z4414,Z289,Z289⟩,⟨Z1170,(R Z5517 u120 120),Z1170,Z1170⟩,⟨(R u109 Z2116 109),(R (R Z6841 u34 34) u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z503,(R Z4757 u8 8),Z503,Z503⟩,⟨Z1381,(R (R Z5779 u112 112) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2305 45),(R Z7437 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4917 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z6134,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2516 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),(R Z5231 u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,Z2847⟩,⟨⟨(R u103 Z330 103),Z4520,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5580 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2187 u98 98),(R Z7070 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3183⟩,⟨⟨Z539,(R Z4802 u8 8),Z539,Z539⟩,⟨Z1413,(R Z5848 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z7590 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨Z724,(R Z4987 u120 120),Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z6234 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2575,Z3793⟩⟩,⟨⟨⟨Z172,Z4212,Z172,Z172⟩,⟨(R u93 Z1076 93),(R Z5298 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u98 98),Z6570,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u60 Z2958 60)⟩,⟨⟨Z392,(R Z4656 u112 112),Z392,Z392⟩,⟨(R u93 Z1286 93),(R Z5646 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R (R Z7254 u34 34) u98 98),Z2240,Z2240⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z562,(R Z4839 u8 8),Z562,Z562⟩,⟨(R u84 Z1447 84),Z5980,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2364 109),(R (R Z7735 u34 34) u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3533⟩,⟨⟨Z784,(R Z5025 u120 120),Z784,Z784⟩,⟨Z1623,(R Z6294 u80 80),Z1623,Z1623⟩,(R u113 Z2614 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4030 u8 8) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z5093,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),Z6386,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2756⟩,⟨⟨Z267,(R Z4356 u120 120),Z267,Z267⟩,⟨Z1143,Z5474,Z1143,Z1143⟩,⟨Z2044,Z6753,Z2044,Z2044⟩,Z3037⟩,⟨⟨Z478,(R Z4737 u8 8),Z478,Z478⟩,⟨Z1355,(R Z5721 u120 120),Z1355,Z1355⟩,⟨Z2277,(R Z7408 u80 80),Z2277,Z2277⟩,Z3317⟩,⟨⟨Z593,(R (R Z4890 u8 8) u120 120),Z593,Z593⟩,⟨(R u93 Z1496 93),(R (R Z6062 u34 34) u98 98),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2490 49),Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z5173 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1849,(R (R Z6454 u34 34) u98 98),Z1849,Z1849⟩,(R Z2810 u39 39)⟩,⟨⟨Z293,(R Z4450 u112 112),Z293,Z293⟩,⟨Z1193,Z5530,Z1193,Z1193⟩,⟨(R Z2158 u34 34),Z6914,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u60 Z3067 60)⟩,⟨⟨Z507,(R (R Z4764 u8 8) u120 120),Z507,Z507⟩,⟨Z1394,(R Z5798 u120 120),Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R (R (R Z7451 u34 34) u80 80) u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422⟩,⟨⟨Z671,(R Z4932 u112 112),Z671,Z671⟩,⟨(R u93 Z1530 93),Z6154,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2521 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1033 84),(R Z5254 u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1924,(R (R Z6536 u34 34) u98 98),Z1924,Z1924⟩,(R u64 Z2855 64)⟩,⟨⟨(R u103 Z335 103),(R Z4538 u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1230,(R Z5593 u112 112),Z1230,Z1230⟩,⟨Z2209,(R Z7189 u80 80),Z2209,Z2209⟩,(R Z3207 u128 128)⟩,⟨⟨Z545,(R (R Z4809 u8 8) u120 120),Z545,Z545⟩,⟨Z1419,(R Z5858 u120 120),Z1419,Z1419⟩,⟨(R u45 Z2331 45),(R (R Z7645 u34 34) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨Z747,Z5002,Z747,Z747⟩,⟨(R u29 Z1569 29),Z6247,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2579 49),Z3813⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4234 u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1091,(R Z5305 u112 112),Z1091,Z1091⟩,⟨(R u103 Z2009 103),Z6586,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2978⟩,⟨⟨(R Z401 u80 80),(R Z4676 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1304,(R Z5659 u120 120),Z1304,Z1304⟩,⟨(R u60 Z2245 60),(R Z7295 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z567,(R (R Z4854 u8 8) u112 112),Z567,Z567⟩,⟨(R u84 Z1456 84),(R (R Z5990 u34 34) u98 98),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2383 45),(R (R Z7749 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3542⟩,⟨⟨Z793,(R Z5042 u112 112),Z793,Z793⟩,⟨Z1627,(R Z6307 u80 80),Z1627,Z1627⟩,Z2626,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21242 ok21242)
