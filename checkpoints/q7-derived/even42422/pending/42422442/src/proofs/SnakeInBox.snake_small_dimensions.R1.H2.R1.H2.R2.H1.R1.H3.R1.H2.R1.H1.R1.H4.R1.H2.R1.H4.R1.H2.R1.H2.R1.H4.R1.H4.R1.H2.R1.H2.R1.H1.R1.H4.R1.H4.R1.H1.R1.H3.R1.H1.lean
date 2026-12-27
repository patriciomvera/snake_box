import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s35351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310323415) (lf 130852890460196) (lf 57349)) (node (lf 1351843) (lf 878301993096364056) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7527136356769936703512) (lf 8523358271) (lf 8523358271)) (node (lf 123709622493385) (lf 10402988040) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13356032135) (lf 3260685) (lf 8707610890496253411364) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 954870333990141982) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 105565330604086) (lf 48933166964805) (lf 48933166964805)) (node (lf 12987084341976450695248) (lf 90169080578056) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 96217938911367) (lf 3473723) (lf 9076843028238220197958) (lf 96217938911367)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 7822338308443889827870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798631) (lf 666609719254876172) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 3195235) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 7527091316375616405520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 8264952088618760306734) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 7674521155976508391444) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1204363) (lf 135256306548920) (lf 108863999754296) (lf 1204363)) (node (lf 8412490009117514285188) (lf 13087637548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 95668115193886) (lf 17114325151) (lf 17114325151)) (node (lf 680011) (lf 10403102742) (lf 680011) (lf 680011))) (node (node (lf 92919001325703) (lf 3424537) (lf 1062939680603734052) (lf 92919001325703)) (node (lf 11611234469) (lf 1008898686447255592) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 942183) (lf 8560027915313891016712) (lf 942183) (lf 942183))) (node (node (lf 1225023080250851336) (lf 3342661) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 95667175669776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 9371756729744811786280) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 7969732107153134878732) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13745439023113) (lf 3195253) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 95667712540696) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834291348) (lf 7084369478396991160372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1990771) (lf 6789140490831622602772) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630814725) (lf 115457138711704186634616894) (lf 129755660517446) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 13691543628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 112161460944936) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 1048603) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3309863) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 918829992434565166) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455598217) (lf 7084324430306089467934) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3457359) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7526983229984559317008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448785) (lf 9371954888128416448552) (lf 5436448785) (lf 5436448785)) (node (lf 15906726091) (lf 9002947933666353479692) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307280507017) (lf 3473791) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 7822131139562495524888) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 7527136373262611120182) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007283) (lf 8560262109091584475156) (lf 2007283) (lf 2007283)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 14496563288) (lf 4764803079)) (node (lf 128104447402149) (lf 17047249022) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 100067235512366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1040479) (lf 7231790284410349322248) (lf 1040479) (lf 1040479))) (node (node (lf 7527046280383705464964) (lf 3391797) (lf 9076734940747651481668) (lf 7527046280383705464964)) (node (lf 11745435793) (lf 1144019869408149568) (lf 11745435793) (lf 11745435793)) (node (lf 15772262603) (lf 8264952079822667284510) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1044909888931430408) (lf 16443613413) (lf 16443613413))) (node (node (lf 954846693886673028) (lf 3277145) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 9371720687753653223440) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 7527136367765052981292) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941733) (lf 135249460641806) (lf 1941733) (lf 1941733))) (node (node (lf 1269899) (lf 900827137522073616) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 6641611576436974796824) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 7822338327135587500096) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 7674728322658879438870) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 548875) (lf 16577896681) (lf 101166210285606) (lf 548875)) (node (lf 1351717) (lf 918823944382414872) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 9371810764144247308312) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 10403020812) (lf 14564368537) (lf 14564368537))) (node (node (lf 22541129293831) (lf 3440913) (lf 828752499980042276) (lf 22541129293831)) (node (lf 11745452171) (lf 1008895937332641822) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 123157516910646) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961617) (lf 108860778528776) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783713206245908618) (lf 3375425) (lf 8707836094666878156880) (lf 783713206245908618)) (node (lf 16308953267) (lf 83572547584016) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 8265105202209998159902) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488019) (lf 3228009) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 7527136352371890192400) (lf 31339772813337) (lf 31339772813337)) (node (lf 117112149942421) (lf 8264961095818015064110) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 101165002326036) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1597587) (lf 1040507) (lf 135252279214136) (lf 1597587)) (node (lf 30239724216359) (lf 12080930868) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806492703664705601592) (lf 109961766567966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827037) (lf 11140382747) (lf 1827037) (lf 1827037))) (node (node (lf 92919001391241) (lf 3473695) (lf 828753599491670054) (lf 92919001391241)) (node (lf 15906218149) (lf 864785697394393132) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 139651667968076) (lf 114912455614661) (lf 114912455614661)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956873) (lf 3293511) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 109960827043856) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 7896026211044618059816) (lf 7449747471) (lf 7449747471)) (node (lf 1908967) (lf 7674593209172499939340) (lf 1908967) (lf 1908967))) (node (node (lf 48929945346057) (lf 3228023) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107875993) (lf 109961363914776) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426915254295) (lf 7527136372163099492404) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 7231952420594004721684) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 140204243271870) (lf 13288603718) (lf 13221568645)) (node (lf 57727112241189) (lf 14227767363) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 139649252048936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 936856482887630916) (lf 1843421) (lf 1843421))) (node (node (lf 1155085) (lf 3375405) (lf 8560226100085774745656) (lf 1155085)) (node (lf 11745452175) (lf 900818892459933748) (lf 11745452175) (lf 11745452175)) (node (lf 128107668971721) (lf 8264916051025648255006) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 6715371526736136437776) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 6715425585324827770924) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469458493610) (lf 81373390077966) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007061) (lf 878285499884830736) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 6346436649659320827928) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 9371810780636921724982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 101165136543766) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 15570305128) (lf 2617434119)) (node (lf 101716168335497) (lf 878296495940796446) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839069255) (lf 116559910174766) (lf 5839069255) (lf 5839069255)) (node (lf 17114603743) (lf 8559955857719852957704) (lf 17114603743) (lf 17114603743))) (node (node (lf 1171471) (lf 3522869) (lf 972885280242204740) (lf 1171471)) (node (lf 1433745) (lf 918844280247222339) (lf 1433745) (lf 1433745)) (node (lf 44535388921925) (lf 7527091324072197799966) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 1098953084459974664) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087250813060) (lf 3473755) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107859607) (lf 7527055287578597376016) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 1941677) (lf 8560027918612425900046) (lf 1941677) (lf 1941677))) (node (node (lf 10551960982613777399830) (lf 954870333050617872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 7822203197156533583896) (lf 4362575925) (lf 4362575925)) (node (lf 12691760790363645214744) (lf 8265096213702441074752) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086115580952630) (lf 891795198181949462) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 1138821) (lf 16577798329) (lf 118758396592166) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 10940039198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 7822338305145354944536) (lf 12953575599) (lf 12953575599)) (node (lf 14564270233) (lf 972854493581082636) (lf 14564270233) (lf 14564270233))) (node (node (lf 40134926016521) (lf 3522835) (lf 7969885242734605287460) (lf 40134926016521)) (node (lf 59926403964965) (lf 783718705078321192) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 116561118134336) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709958095056) (lf 129751499767816) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9346855575561) (lf 3506497) (lf 8781713142954398154832) (lf 9346855575561)) (node (lf 31339638579221) (lf 6641512492847125954576) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 6641602578033813061672) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 118756651761676) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782210711) (lf 3244397) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 7822338300747308433424) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771093) (lf 7896071250339426730030) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040927441) (lf 118757188632596) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1409359877) (lf 16376496348) (lf 118760409858116) (lf 1409359877)) (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 123155906297886) (lf 12953575609) (lf 12953575609)) (node (lf 1827027) (lf 13288128539) (lf 1827027) (lf 1827027))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 8707800042780114944038) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 918841537910636588) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 123159664394326) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876163) (lf 747672313524437000) (lf 1876163) (lf 1876163))) (node (node (lf 14026940557) (lf 3375437) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 123154966773776) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407054918) (lf 8265006128515753967656) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15638241481) (lf 828739305840508940) (lf 15638241481) (lf 15638241481))) (node (node (lf 48932092846101) (lf 3449251) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 123155503644696) (lf 12953526453) (lf 12953526453)) (node (lf 103366625961301253300994070) (lf 7527172400960118521908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019665060905138) (lf 7674728321559367811092) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 130855843250256) (lf 11074183301)) (node (lf 31338833158153) (lf 14362894422) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 105564659515436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3522861) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 16040452239) (lf 1144013272338382900) (lf 16040452239) (lf 16040452239)) (node (lf 8560262142083443769540) (lf 7527055295275178770462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 8707800026287440527368) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840614172431630340) (lf 3539285) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 7895963147455695224848) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396644407632368042000) (lf 7896017206044386557996) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13429720636300764741676) (lf 101164599672846) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 972878684850667668) (lf 711647910458277904) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 417835) (lf 7084306412609045069848) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 7896125297933001785398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 127553416003606) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 135255903092846) (lf 10134560903)) (node (lf 11342749833) (lf 810737553727979550) (lf 11342749833) (lf 11342749833)) (node (lf 127008023044231) (lf 100067638165556) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 666607520231620616) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603750411) (lf 3473719) (lf 8707800060372300988486) (lf 25840603750411)) (node (lf 1417361) (lf 963880284506996808) (lf 1417361) (lf 1417361)) (node (lf 59928820162629) (lf 7822284265248361283614) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 6715425569931664982032) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 9371846803936382615596) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 7969876223440722624526) (lf 15906480301) (lf 15906480301))) (node (node (lf 122606218043535) (lf 10939990040) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581245) (lf 7527082313574408159256) (lf 1581245) (lf 1581245)) (node (lf 119311441764553) (lf 9371954901322555981888) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783975) (lf 91270471270436) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138823) (lf 16443449529) (lf 134151559610406) (lf 1138823)) (node (lf 125906229502117) (lf 11274838056) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 8265105198911463276568) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 828743699054944276) (lf 761931) (lf 761931))) (node (node (lf 79791760605864921497911300) (lf 3162391) (lf 972867688056160292) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 878307491728326696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 876645) (lf 9127854088) (lf 876645) (lf 876645))) (node (node (lf 1224988445433233416) (lf 3195205) (lf 1071975467160813656) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 9371630615761105649680) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 7379508369780556333096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 134149814779916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 9371954874934276915216) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8117540287063797563540) (lf 8265042160611307880494) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1941737) (lf 134150351650836) (lf 1941737) (lf 1941737)))) (node (node (node (lf 2483134469) (lf 134156258083004) (lf 13154385988) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 13087801408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 98967321215016) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 15973179502) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 8707908129171172032550) (lf 7379454317793767399558)) (node (lf 61027123585063) (lf 810743601377476654) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502125705) (lf 7084306415907579953182) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3539277) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 6641539514444890226704) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879004368910) (lf 7822338313941447966760) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15638012073) (lf 891789700623810572) (lf 15638012073) (lf 15638012073))) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 6641539518842936737816) (lf 12953526425) (lf 12953526425)) (node (lf 119311441748167) (lf 9371864822732938641460) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675403390463279156) (lf 7969885233938512265236) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1105927) (lf 3195139) (lf 127557845188696) (lf 1105927)) (node (lf 10920724715757726105608) (lf 15033983072) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 112713432342661) (lf 117659287601196) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338079) (lf 8707502788712033533960) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787525) (lf 3457327) (lf 891820486949388356) (lf 112709673787525)) (node (lf 11745468585) (lf 918841539252813888) (lf 11745468585) (lf 11745468585)) (node (lf 8560262142083443769480) (lf 6715425577628246376478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 8781623031379431981064) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190661) (lf 3473751) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 6715389541134645952528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432081) (lf 7527091331768779194412) (lf 14027432081) (lf 14027432081)) (node (lf 15906726093) (lf 118756785979406) (lf 15906726093) (lf 15906726093))) (node (node (lf 253979) (lf 878297594512916496) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 6641602569237720039448) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 7527172407557188288576) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547829) (lf 10067378198) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 16509829238) (lf 11208351879)) (node (lf 128104447385737) (lf 900827138461597726) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70925010280529) (lf 7969669054559328321544) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96216999387275) (lf 3211577) (lf 8560262136579375169606) (lf 96216999387275)) (node (lf 1581201) (lf 963882476215304259) (lf 1581201) (lf 1581201)) (node (lf 100344827939109294114947140) (lf 7527172388865490616350) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986864231) (lf 7305577262904345001996) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 8264952072126085890064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 9371900847131911159852) (lf 64327135158341) (lf 64327135158341)) (node (lf 13503584176538450182190) (lf 8560262105793049591822) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 999903581552459918) (lf 878288798956634136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 7527091320773662916632) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 9371954905720602493000) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 114360215797796) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 286727) (lf 140204310192311) (lf 134151425392676) (lf 286727)) (node (lf 1368227) (lf 878307490654584856) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 7822284261949826400280) (lf 4228309039) (lf 4228309039)) (node (lf 15101272277) (lf 666609712476880908) (lf 15101272277) (lf 15101272277))) (node (node (lf 7305658333200028598407) (lf 3293453) (lf 747687706687225892) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 963859941058854942) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 12987084341976450662480) (lf 91268592222216) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 6420178585566483398790) (lf 3506491) (lf 1062958372301406278) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 1144030866671910996) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 7896125284738862252062) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 82472767504396) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 3309923) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 7822239221555506102288) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718383) (lf 8559964871516177481748) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1335435) (lf 1108019664322756792) (lf 114361557975096) (lf 1335435)) (node (lf 8412526037914533249156) (lf 11678277678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 98966650126366) (lf 1581121) (lf 1581121)) (node (lf 679963) (lf 10067337238) (lf 679963) (lf 679963))) (node (node (lf 110512261111943) (lf 3359007) (lf 7231952430489609371686) (lf 110512261111943)) (node (lf 15906218155) (lf 1144006675268616232) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 116561923440716) (lf 57729796874249) (lf 57729796874249)) (node (lf 843843) (lf 8707601867903835865096) (lf 843843) (lf 843843))) (node (node (lf 1225023080250834952) (lf 3162439) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93091568025198314593337380) (lf 98965710602256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436432455) (lf 7084369471799921393704) (lf 5436432455) (lf 5436432455)) (node (lf 13282128667113555558440) (lf 8781388846397831544844) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759301653) (lf 3228021) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719529) (lf 98966247473176) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761367) (lf 7896026217641687826484) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 7969732111551181389844) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 9463472261) (lf 115457138711704186097745982) (lf 130855172161606) (lf 9463472261)) (node (lf 1384489) (lf 13690830915) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1269888) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3326247) (lf 7674728341350577111096) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1008901984982138926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906181) (lf 7379472335485979164702) (lf 128107668906181) (lf 128107668906181)) (node (lf 1597603) (lf 882780302345797640) (lf 1597603) (lf 1597603))) (node (node (lf 12013723795) (lf 3490127) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 7822131135164449013776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 6715398563727063498796) (lf 6510223433) (lf 6510223433)) (node (lf 15906726059) (lf 8560262104693537964044) (lf 15906726059) (lf 15906726059))) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 7895918115857467949080) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 7822284278442500816950) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 972858891963138068) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 129757942218856) (lf 1543626759)) (node (lf 12416524455) (lf 756694358199435294) (lf 12416524455) (lf 12416524455)) (node (lf 8412670170696942895236) (lf 105564793733166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778271) (lf 7305577260705321746440) (lf 778271) (lf 778271))) (node (node (lf 918828891648401546) (lf 3424565) (lf 936856483223175236) (lf 918828891648401546)) (node (lf 1433769) (lf 1144019866924638272) (lf 1433769) (lf 1433769)) (node (lf 13758980235) (lf 9371756724247253647390) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 8781713103371979554824) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813074) (lf 3359067) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 6641611572038928285712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 9530507278) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 918823943845543952) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 6715398552731947221016) (lf 1400987) (lf 1400987)) (node (lf 53332287332377) (lf 7896125303430559924288) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975031351) (lf 8560172038198548529174) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 286739) (lf 16577896665) (lf 107763280150566) (lf 286739)) (node (lf 29140078370853) (lf 918817891968114712) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 7527172385566955733016) (lf 8523341871) (lf 8523341871)) (node (lf 15101272265) (lf 9396248588) (lf 15101272265) (lf 15101272265))) (node (node (lf 40133315338247) (lf 3457297) (lf 7305793448880598712356) (lf 40133315338247)) (node (lf 15772016811) (lf 1144021518340046878) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013431976714764496) (lf 114358336749576) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206245908614) (lf 3408193) (lf 8781623070961850581072) (lf 783713206245908614)) (node (lf 16308920467) (lf 5829855753602429288464) (lf 16308920467) (lf 16308920467)) (node (lf 112713566560397) (lf 9371909846634584522782) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532435) (lf 3309929) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 7822284257551779889168) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510599237829) (lf 9371765740242601426990) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040960233) (lf 107762072190996) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 7158066364012550996100) (lf 1007731) (lf 12349079608) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 12080144436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441222253865320508) (lf 112160789856286) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3490079) (lf 7969876236634862157862) (lf 110511187435657)) (node (lf 12684992653) (lf 878307491996762156) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 117661971955796) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581))) (node (node (lf 114908697059465) (lf 3342663) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 112159850332176) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698375) (lf 8264961092519480180776) (lf 7449698375) (lf 7449698375)) (node (lf 15638257865) (lf 747674512547692556) (lf 15638257865) (lf 15638257865))) (node (node (lf 48932092846103) (lf 3252619) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416639145) (lf 112160387203096) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 7896071253637961613364) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 7674674278363839266836) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000375941) (lf 140204243140798) (lf 118761215164496) (lf 10000375941)) (node (lf 31338833174537) (lf 14228676692) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 95669054717996) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 114357799878683) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740152582155) (lf 3391789) (lf 936849886153408568) (lf 24740152582155)) (node (lf 12819226791) (lf 918833290969448500) (lf 12819226791) (lf 12819226791)) (node (lf 119311039013001) (lf 9371720695450234617886) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 891787501600555016) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930791) (lf 7379454313390888255504) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 7084360466799689891884) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941613) (lf 82472901722126) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007049) (lf 10939924496) (lf 119309428007049) (lf 119309428007049)) (node (lf 516139) (lf 6420223625954293252120) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 7527172402059630149686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 108861718052886) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 130857722298476) (lf 4764917767)) (node (lf 128105521160359) (lf 783715955963707422) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321375) (lf 8781316786604770230280) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603766799) (lf 3359031) (lf 9076843027138708570180) (lf 25840603766799)) (node (lf 1417385) (lf 918844288233209928) (lf 1417385) (lf 1417385)) (node (lf 59928551710789) (lf 8264961087021922041886) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7822203192758487072784) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 7527172396562072010796) (lf 16309199059) (lf 16309199059)) (node (lf 15906480301) (lf 8707601871202370748430) (lf 15906480301) (lf 15906480301))) (node (node (lf 10551960982613777399822) (lf 963849490866397200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7895990173451506008088) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438467608) (lf 9371900858127027437632) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783987) (lf 8560226081394077073430) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 16577667257) (lf 127554489745446) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 10603749406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 7896125281440327368728) (lf 12953575583) (lf 12953575583)) (node (lf 8265118743802991411352) (lf 10403037198) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 40134926082057) (lf 3195157) (lf 8560181053094384680996) (lf 40134926082057)) (node (lf 59927477723173) (lf 810740302842593320) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852101) (lf 117660629778496) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709958062288) (lf 130851011411976) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 44531361898509) (lf 3522881) (lf 1098992666878574672) (lf 44531361898509)) (node (lf 64324987412517) (lf 7379382255796850196496) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 7822194198753371848744) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 127552744914956) (lf 16577781959) (lf 16577781959))) (node (node (lf 6715326495144419672198) (lf 3260781) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 9371864802941729341456) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 8265006131814288850990) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958121) (lf 127553281785876) (lf 1958121) (lf 1958121)))) (node (node (node (lf 2483101701) (lf 16376496316) (lf 127556503011396) (lf 2483101701)) (node (lf 127005875314855) (lf 13087719478) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624304824) (lf 139648580960286) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 936839990548758566) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 1008900885470511148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 139652339056726) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131))) (node (node (lf 14026940553) (lf 3391821) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025301) (lf 139647641436176) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322848423588385046542) (lf 7527172394363048755240) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1908937) (lf 7674728317161321299980) (lf 1908937) (lf 1908937))) (node (node (lf 48932092846089) (lf 3187075) (lf 48932092846089) (lf 48932092846089)) (node (lf 101716973658265) (lf 139648178307096) (lf 101716973658265) (lf 101716973658265)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 7969876226739257507860) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 211114890608704) (lf 134154378182736) (lf 13221666949)) (node (lf 57728185999397) (lf 15033172003) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 6789032397843495747592) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3359023) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 131403384971407) (lf 878307492667850806) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 7822203200455068467230) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 936823497874341896) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 3359063) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 8264898028930557345808) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 8264952087519248678956) (lf 14027432137) (lf 14027432137)) (node (lf 1639370194860736556) (lf 107761669537806) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 7969822186296669536392) (lf 878288798419763216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558540946620442) (lf 7379454317788934766616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 8265060179407863906358) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 130851950936086) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 15972958318) (lf 11208302727)) (node (lf 15637749925) (lf 878300893987373086) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575462789314) (lf 105565196386356) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144037465621446814) (lf 82472499068936) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 3154239499) (lf 3506487) (lf 9002947965552190685254) (lf 3154239499)) (node (lf 12953395345) (lf 1144024269602144328) (lf 12953395345) (lf 12953395345)) (node (lf 44535388872717) (lf 7896071241543333707806) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986815079) (lf 6051198665889813790732) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3408225) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 7379508356586416799760) (lf 135802505322647) (lf 135802505322647)) (node (lf 16309182611) (lf 7822338316140471222316) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 891790800135438350) (lf 1957999) (lf 1957999))) (node (node (lf 855771350710796430) (lf 10201096216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 9371756720948718764056) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 7822338331533634011208) (lf 14564384981) (lf 14564384981)) (node (lf 17114783959) (lf 101166076067876) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1204359) (lf 15638143161) (lf 135251071254566) (lf 1204359)) (node (lf 125906229436549) (lf 13087604776) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 9371909843336049639448) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 81372450611220) (lf 1007709) (lf 1007709))) (node (node (lf 79791760605869319544422404) (lf 3277079) (lf 8707908128071660404772) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 900812295390167080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 116561655005256) (lf 48933166948361) (lf 48933166948361)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181))) (node (node (lf 10035389073414974177288) (lf 3227973) (lf 1098997064925085784) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 86871082516496) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 7527082322370501181480) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 135249326424076) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 3482023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 86871619387416) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406036) (lf 7822338317239982850094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941713) (lf 135249863294996) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4630618117) (lf 2089087) (lf 114362497499206) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 13423108168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 100066832859176) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 16509747227) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 1044926381605847078) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 864786796906020910) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 7895963155152276619294) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315))) (node (node (lf 82814444134824463330082835) (lf 3359055) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6936804533563976614036) (lf 6715326490739862650896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 7896125290236420390952) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 7969930265536739541004) (lf 1925227) (lf 1925227))) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416524441) (lf 7084261376612771282968) (lf 12416524441) (lf 12416524441)) (node (lf 122610110881991) (lf 8265105214304626065460) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463148084) (lf 8560181044298291658772) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 129756868477016) (lf 1006706695)) (node (lf 11342766245) (lf 17046683683) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 778327) (lf 81372987424776) (lf 778327) (lf 778327))) (node (node (lf 112711552868493) (lf 3506479) (lf 7969930296323065118788) (lf 112711552868493)) (node (lf 11745468561) (lf 954868679756505152) (lf 11745468561) (lf 11745468561)) (node (lf 8560262142083443753096) (lf 7084360459103108497438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 9076770936559321677832) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235077) (lf 3490135) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 7527046280379342618640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206729) (lf 7822239236948668891180) (lf 15101206729) (lf 15101206729)) (node (lf 15906726061) (lf 127552879132686) (lf 15906726061) (lf 15906726061))) (node (node (lf 221203) (lf 864780748316999696) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 7084324427007554584600) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 7822320312737077985344) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443416757) (lf 7305739397988488773654) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 12416524425) (lf 918823944785068062) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106390194929471084095537232) (lf 8559964864919107715080) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 87420906365063) (lf 3359035) (lf 8707836089169320017990) (lf 87420906365063)) (node (lf 864786797510852752) (lf 1144026463994478659) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 100344237589254090412032012) (lf 7822320294045380313118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 7674512144379207122956) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9371756716550672252944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 9371909854331165917228) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718443) (lf 82473304375316) (lf 17114718443) (lf 17114718443))) (node (node (lf 8191210140077751713934) (lf 756694357796782104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7822239225953552613400) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 9371900864724097204300) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 118758262374436) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 548871) (lf 135805189939383) (lf 135250937036836) (lf 548871)) (node (lf 1400995) (lf 900809545872900120) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7896071238244798824472) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 666609718919331852) (lf 14564368585) (lf 14564368585))) (node (node (lf 1122313) (lf 3375377) (lf 8560118002699601379364) (lf 1122313)) (node (lf 11745468587) (lf 963857187447791646) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 116560447045686) (lf 40136939708425) (lf 40136939708425)) (node (lf 12987084341976316444752) (lf 101164197019656) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 711647915559436422) (lf 3522875) (lf 1098987169320435782) (lf 711647915559436422)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 9371864810638310735902) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 3178857) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 8264961079325340647440) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 7527091332868290822190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485231) (lf 90169885884436) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597579) (lf 135255501242552) (lf 118759604551736) (lf 1597579)) (node (lf 8412526040113556504708) (lf 11677491246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 614427) (lf 891795194289283094) (lf 614427) (lf 614427))) (node (node (lf 84122371432581) (lf 3408159) (lf 7674674288259443916838) (lf 84122371432581)) (node (lf 12684992677) (lf 783720904101576748) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745161) (lf 117661435084876) (lf 57730333745161) (lf 57730333745161)) (node (lf 876611) (lf 738665114269679624) (lf 876611) (lf 876611))) (node (node (lf 79724190736521) (lf 3211591) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 100065222246416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449747527) (lf 7379517376979811090472) (lf 7449747527) (lf 7449747527)) (node (lf 1621353597059530792) (lf 9076536751577721241612) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 48929945346069) (lf 3277173) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 100065759117336) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254343) (lf 8264961099116549947444) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679219) (lf 9076536755975767752724) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 134153707094086) (lf 10000343173)) (node (lf 31338833174565) (lf 13691805772) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 15101305045) (lf 891820483057057819) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3424553) (lf 9076680890955053170744) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 819754099167117364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502109321) (lf 7527046288075924013086) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 3539279) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 6420223621556246741008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436416017) (lf 7084333445201925619756) (lf 5436416017) (lf 5436416017)) (node (lf 16040943819) (lf 972854493916626956) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094446217) (lf 3539327) (lf 101715094446217) (lf 101715094446217)) (node (lf 499739) (lf 8264852997332330070040) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 7896071254737473241142) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 90170020102166) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 130857453863016) (lf 2617368583)) (node (lf 11342766217) (lf 878294296917508126) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 109962840309806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523603999) (lf 7674512142180183867400) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3473717) (lf 8560262135479863541828) (lf 918828891447050372)) (node (lf 12953444497) (lf 1144021520621748288) (lf 12953444497) (lf 12953444497)) (node (lf 1053954476615417994) (lf 7084369466302363254814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 1062924287440945160) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 3391835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 6715398548333900709904) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 7896071249239915102252) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 6125057700878335901710) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551816850382935736334) (lf 918813493921603600) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 855787295240175770) (lf 7084333434206809341976) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48933972287513) (lf 9371864829330008408128) (lf 48933972287513) (lf 48933972287513)) (node (lf 13798732086116386258998) (lf 7674737329858134196246) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896633) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 954870333587488792) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 8265042148516679974936) (lf 8523341855) (lf 8523341855)) (node (lf 123709622395033) (lf 738667307118845964) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 22541666230281) (lf 3490065) (lf 7969876235535350530084) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 774711505823563816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 109964048269376) (lf 57730333745223) (lf 57730333745223)) (node (lf 1013431976714764496) (lf 118756383326216) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206178758790) (lf 3440961) (lf 972891877311971408) (lf 783713206178758790)) (node (lf 1482805) (lf 6198790635077291409424) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 9371954882630858309662) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 108861046964236) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488007) (lf 3342697) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 8265006115321614434320) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 7527136368864564609070) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040960209) (lf 108861583835156) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1089541) (lf 16443613373) (lf 108864805060676) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 13087703092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441222253865320504) (lf 116558836432926) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1810635) (lf 13153894427) (lf 1810635) (lf 1810635))) (node (node (lf 110512261177481) (lf 3522847) (lf 8707755006783841157158) (lf 110512261177481)) (node (lf 15906218125) (lf 900827139401121836) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349))) (node (node (lf 14026940559) (lf 3424585) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 116557896908816) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449698319) (lf 7527136365566029725736) (lf 7449698319) (lf 7449698319)) (node (lf 1908965) (lf 8560117989505461846028) (lf 1908965) (lf 1908965))) (node (node (lf 31337759285257) (lf 3309943) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 116558433779736) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8560117993903508357140) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074117765) (lf 140203706269886) (lf 127557308317776) (lf 11074117765)) (node (lf 57728185999399) (lf 14362632278) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943860034904130) (lf 98967589650476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810645) (lf 5460866824533992112136) (lf 1810645) (lf 1810645))) (node (node (lf 42334217707533) (lf 3440941) (lf 1044936277210497080) (lf 42334217707533)) (node (lf 11745419407) (lf 954862087988478004) (lf 11745419407) (lf 11745419407)) (node (lf 128107132035209) (lf 6715398556030482104350) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 7969930263337716285448) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 7527028265980833103888) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 7527082324569524437036) (lf 53331750395921) (lf 53331750395921)) (node (lf 59930564993069) (lf 90169483231246) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 828746454143238280) (lf 9664225296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516123) (lf 6641584554839210524696) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 7896107283534492270646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 114359276273686) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 135255768875116) (lf 4765048839)) (node (lf 128104447402121) (lf 783713201077731358) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 123156980039726) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 9002677715489687502856) (lf 17114587351) (lf 17114587351))) (node (node (lf 2080514063) (lf 3408183) (lf 7969930297422576746566) (lf 2080514063)) (node (lf 12953428113) (lf 954873083104755784) (lf 12953428113) (lf 12953428113)) (node (lf 42336231399437) (lf 9371765731446508404766) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041038983332) (lf 7674485122781442850828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650343447) (lf 3539291) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8264925050528321617936) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 7896107278036934131756) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 8707610878401625505806) (lf 15906676941) (lf 15906676941))) (node (node (lf 86441664369572064459407374) (lf 963877532305375248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 6715425574329711493144) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210304249880) (lf 8265105220901695832128) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577880279) (lf 936831194455736342) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1335429) (lf 16443580633) (lf 129753513033766) (lf 1335429)) (node (lf 99517145063557) (lf 13087522846) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 9371864807339775852568) (lf 17114341567) (lf 17114341567)) (node (lf 778333) (lf 9530466318) (lf 778333) (lf 778333))) (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 891802894763343908) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 819747495654899752) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709823844560) (lf 134149546344456) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 44531361898505) (lf 3547567) (lf 8781695132953935151192) (lf 44531361898505)) (node (lf 33538930286629) (lf 7526956208386795044880) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 7084333443002902364200) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 129751768203276) (lf 16577781927) (lf 16577781927))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638497305) (lf 8265096187314162008080) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704470204565) (lf 9371810776238875213870) (lf 134704470204565) (lf 134704470204565)) (node (lf 1958097) (lf 129752305074196) (lf 1958097) (lf 1958097)))) (node (node (node (lf 4630585349) (lf 16376365244) (lf 130855037943876) (lf 4630585349)) (node (lf 100617059360903) (lf 12886237248) (lf 100617059360903) (lf 100617059360903)) (node (lf 1597507) (lf 94569274638376) (lf 1597507) (lf 1597507)) (node (lf 1826971) (lf 14496235547) (lf 1826971) (lf 1826971))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 8560262118987189125158) (lf 7379454313395251101828)) (node (lf 1433647) (lf 1008913530458210348) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 139653010145376) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 3457357) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 6198817656675055681552) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879407054862) (lf 7896107275837910876200) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1908905) (lf 7969876222341210996748) (lf 1908905) (lf 1908905))) (node (node (lf 10330573028832560988180) (lf 3219847) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622761) (lf 6346391613663047041048) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215052822) (lf 7822338320538517733428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 64329148440629) (lf 8560172037099036901396) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 135253889826896) (lf 13221798021)) (node (lf 57727112224777) (lf 15033720928) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 112161729380396) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 7969624018563054534664) (lf 794719) (lf 794719))) (node (node (lf 112709673787531) (lf 3408175) (lf 9002902928456405270596) (lf 112709673787531)) (node (lf 131403384938639) (lf 963877534855512118) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 7895990176750040891422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 8560262102494514708488) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 9371702673355143708688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 9371756731943835041836) (lf 15101206733) (lf 15101206733)) (node (lf 1639370194458083372) (lf 108861181181966) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 972878684850667656) (lf 878296495001272336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 8264898033328603856920) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 8265105215404137693238) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 134150485868566) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 135256305746036) (lf 13355786375)) (node (lf 101716168319113) (lf 878301993499017246) (lf 101716168319113) (lf 101716168319113)) (node (lf 963880284776317062) (lf 109963242962996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297))) (node (node (lf 3154370575) (lf 3522871) (lf 9076734941847163109446) (lf 3154370575)) (node (lf 1581225) (lf 954875276826345539) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 8265006123018195828766) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 6789068428839538032652) (lf 7047274567) (lf 7047274567))) (node (node (lf 84022336846697872777953286) (lf 3440993) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 7527082309176361648144) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 8265060173910305767468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449927727) (lf 7969930266636251168782) (lf 7449927727) (lf 7449927727))) (node (node (lf 999886538786652302) (lf 13087473688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548469) (lf 7084369463003828371480) (lf 1548469) (lf 1548469)) (node (lf 119311441764505) (lf 9371864833728054919240) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783927) (lf 107763145932836) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1335431) (lf 135256306680024) (lf 11141120038) (lf 1335431)) (node (lf 6641602578041397330052) (lf 11544059948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 92369580261406) (lf 12819226783) (lf 12819226783)) (node (lf 761883) (lf 81372451397652) (lf 761883) (lf 761883))) (node (node (lf 79791760605869320014209030) (lf 3326231) (lf 1044925282094219300) (lf 79791760605869320014209030)) (node (lf 11068532865973856059404) (lf 900812289283219496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 827459) (lf 6789140484234552836104) (lf 827459) (lf 827459))) (node (node (lf 10035389073414974177288) (lf 3260741) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299813) (lf 92368640737296) (lf 64325524299813) (lf 64325524299813)) (node (lf 8707854109071898132620) (lf 7822230227550390878248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621353597059760200) (lf 9396289548) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551422750854) (lf 3539315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 92369177608216) (lf 101717107974313) (lf 101717107974313)) (node (lf 9002984002601856041108) (lf 9371864819434403758126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1908945) (lf 9933160468) (lf 1908945) (lf 1908945)))) (node (node (node (lf 2483200005) (lf 70927023792239) (lf 118760544075846) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 13422362691) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 105564391079976) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 16510050422) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3211559) (lf 8781713119864653971494) (lf 1138699)) (node (lf 11142112669538808283150) (lf 878307492130979886) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013061) (lf 8264898036627138740254) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3408207) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7084261372214724771856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 9371864816135868874792) (lf 5436448841) (lf 5436448841)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084382990303170461848) (lf 7379409281792660979736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804250415303) (lf 9371954894725486215220) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 891794098670321684) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543577607) (lf 3260675) (lf 130856380121176) (lf 1543577607)) (node (lf 101716168335525) (lf 17046986878) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 139649520484396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 6051198663690790535176) (lf 8523604055) (lf 8523604055))) (node (node (lf 774698310208405636) (lf 3522863) (lf 8560226106682844512324) (lf 774698310208405636)) (node (lf 1433773) (lf 954870336271843392) (lf 1433773) (lf 1433773)) (node (lf 630859) (lf 7527082316872943042590) (lf 630859) (lf 630859)) (node (lf 15638241477) (lf 972852294893371400) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 7822194185559232315408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 8264961094718503436332) (lf 14027399313) (lf 14027399313)) (node (lf 15906726093) (lf 129751902421006) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302683) (lf 878307490117713936) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 7527046284777389129752) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 7896107289032050409536) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 7969741127546529169444) (lf 11208417415)) (node (lf 15637881001) (lf 918821190502998046) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 9076473698983914684424) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938927759) (lf 3391803) (lf 972886379753832518) (lf 96217938927759)) (node (lf 1466419) (lf 1144026468625399884) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 7896107270340352737310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927719) (lf 7969660049559096819724) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 7084369458605781860368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 7084360467899201519662) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 6789077440436839301140) (lf 16040943791) (lf 16040943791))) (node (node (lf 303139) (lf 774708756306296856) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8264961083723387158552) (lf 4362592303) (lf 4362592303)) (node (lf 14564384969) (lf 9371909871923351961676) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 127554355527716) (lf 140204310421719) (lf 140204310421719)))))) (node (node (node (node (node (lf 155659) (lf 9372058511608756486326) (lf 11006902308) (lf 155659)) (node (lf 1466531) (lf 900827138058944536) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8265006119719660945432) (lf 8523341879) (lf 8523341879)) (node (lf 119311307448473) (lf 9395462156) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 13745036271623) (lf 3408145) (lf 8781478931584518651940) (lf 13745036271623)) (node (lf 15772000427) (lf 963877533244899358) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 117659958689846) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025179345) (lf 107761266884616) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 783705509597364358) (lf 3350935) (lf 8560262142076933308496) (lf 783705509597364358)) (node (lf 12282388627) (lf 1144037461594194016) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 9371900839435329765406) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782161559) (lf 3211625) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 7379562399781945344016) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 7896026214343152943150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 91269397528596) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1335443) (lf 134155989614776) (lf 127555697705016) (lf 1335443)) (node (lf 1368103) (lf 13087653934) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 105563719991326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 104576584825608356753915930) (lf 82471962238998) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 3440927) (lf 8560118003799113007142) (lf 92919001325701)) (node (lf 11611185293) (lf 810742501865848876) (lf 11611185293) (lf 11611185293)) (node (lf 99135164195684672269221896) (lf 123158993305676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 942147) (lf 6789149491433807593480) (lf 942147) (lf 942147))) (node (node (lf 9731956877) (lf 3260743) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 105562780467216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436399631) (lf 7527091329569755938856) (lf 5436399631) (lf 5436399631)) (node (lf 1621353596925313064) (lf 738667313292935180) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 31337759301641) (lf 3211639) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 105563317338136) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 9371765743541136310324) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395719213236274) (lf 738671711339446292) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11074084997) (lf 140204243271902) (lf 135253218738246) (lf 11074084997)) (node (lf 22542605918217) (lf 14228414548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 891820486613844036) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624270987) (lf 3457321) (lf 7674737348549831868472) (lf 13624270987)) (node (lf 11745452199) (lf 864790095440904244) (lf 11745452199) (lf 11745452199)) (node (lf 128106595131529) (lf 7822194193255813709854) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 7969885227341442498568) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 6641584550441164013584) (lf 1499191) (lf 1499191)) (node (lf 6510223377) (lf 7822203208151649861676) (lf 6510223377) (lf 6510223377)) (node (lf 16040943787) (lf 1044912087954685964) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 3244417) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007677) (lf 9371657641756916432920) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 8265006136212335362102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662517) (lf 91269531746326) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 135255500439656) (lf 4764852231)) (node (lf 15637749927) (lf 774708756708950046) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 112161863598126) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 7969660047360073564168) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891648401540) (lf 3506485) (lf 8781623064364780814404) (lf 918828891648401540)) (node (lf 1581231) (lf 918844286085726280) (lf 1581231) (lf 1581231)) (node (lf 1679437) (lf 7379517371482252951582) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 1071931486695702536) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087049461892) (lf 3440987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 7379481334988652527632) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 8265006130714777223212) (lf 5704933395) (lf 5704933395)) (node (lf 1941709) (lf 6789140487533087719438) (lf 1941709) (lf 1941709))) (node (node (lf 10551960965571011592206) (lf 918841536031588368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 7527055291976643887128) (lf 1548349) (lf 1548349)) (node (lf 53332287234073) (lf 7896161332227578953792) (lf 53332287234073) (lf 53332287234073)) (node (lf 13798700558169410289718) (lf 8560181045397803286550) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1106053) (lf 16577798361) (lf 114360350015526) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 963877532842246168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 9371846792941266337816) (lf 12953575607) (lf 12953575607)) (node (lf 15101272217) (lf 972854491231772684) (lf 15101272217) (lf 15101272217))) (node (node (lf 40133852274697) (lf 3522833) (lf 8560172045895129923620) (lf 40133852274697)) (node (lf 1417261) (lf 878296496611885096) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709958095064) (lf 127552476479496) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1187857) (lf 3473729) (lf 9076843033735778336848) (lf 1187857)) (node (lf 31339638579237) (lf 6420151563962208682000) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323589) (lf 6420241649148895789096) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532423) (lf 3195245) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 7527172381168909221904) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307415701) (lf 7822284274044454305838) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958125) (lf 114359142055956) (lf 1958125) (lf 1958125)))) (node (node (node (lf 872488965) (lf 16443482301) (lf 114362363281476) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 12215148598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441222253865304120) (lf 117658348077086) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1810587) (lf 13154607172) (lf 1810587) (lf 1810587))) (node (node (lf 110512261243017) (lf 3178789) (lf 891803994274971686) (lf 110512261243017)) (node (lf 103915460010125) (lf 918828892922937388) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 139652204838996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885))) (node (node (lf 9731940489) (lf 3457353) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 117657408552976) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449665551) (lf 7822284270745919422504) (lf 7449665551) (lf 7449665551)) (node (lf 15638241481) (lf 8781478918390379118604) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945329673) (lf 3342711) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 117657945423896) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151174) (lf 9371810779537410097204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 1148553160883421374) (lf 129756331606096) (lf 13221601413)) (node (lf 57727112241161) (lf 14362001475) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 100067101294636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810637) (lf 5534653800828964536328) (lf 1810637) (lf 1810637))) (node (node (lf 9887797105876965343236) (lf 3506477) (lf 7674737355146901635140) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 963869287243235380) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906121) (lf 7084333437505344225310) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 8560226073697495678984) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801122309) (lf 3490133) (lf 46732801122309) (lf 46732801122309)) (node (lf 65424767508519) (lf 7822176171160722800656) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750363153) (lf 7822230229749414133804) (lf 53331750363153) (lf 53331750363153)) (node (lf 1639370194860933196) (lf 91268994875406) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 972861642219094152) (lf 13087408144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1007679) (lf 6715371531134182948888) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 7822338321638029361206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 118757322850326) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 15838740588) (lf 9597689991)) (node (lf 12416524453) (lf 878297595452440606) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497927) (lf 139649654702126) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 9076464691784659927048) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154255887) (lf 3424567) (lf 8560226107782356140102) (lf 3154255887)) (node (lf 1581229) (lf 954873085252239432) (lf 1581229) (lf 1581229)) (node (lf 59928551710733) (lf 7527136360068471586846) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 9371729694952907980816) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 8265042159511796252716) (lf 16309215443) (lf 16309215443)) (node (lf 15906676909) (lf 8781478919489890746382) (lf 15906676909) (lf 15906676909))) (node (node (lf 105014031999119) (lf 1144021517400522768) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 7084360455804573614104) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509781) (lf 9371909865326282195008) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880247) (lf 972859991474765846) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 16443580601) (lf 130853024677926) (lf 1597573)) (node (lf 125906229469349) (lf 11275624488) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9371900836136794882072) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 10403086356) (lf 761939) (lf 761939))) (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 8560262117887677497380) (lf 79791760533807327459983364)) (node (lf 11068316684945203691532) (lf 864783498371137576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 139650862661696) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 135249057988616) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3178821) (lf 8781713147352444665944) (lf 44531361882121)) (node (lf 31339638464533) (lf 7895891089861657165840) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 7084360464600666636328) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 130851279847436) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900690) (lf 3162479) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953443865) (lf 9371900831738748370960) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 7527172397661583638574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15906709713) (lf 130851816718356) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1409392645) (lf 15839494332) (lf 135253084520516) (lf 1409392645)) (node (lf 127005875364007) (lf 12885450816) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 95668786282536) (lf 565315) (lf 565315)) (node (lf 1728715) (lf 14496522328) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 972868787567788070) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 1144008874291871788) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906183) (lf 6715371534432717832222) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547))) (node (node (lf 1204243) (lf 3490125) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 6420178585559972954128) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322920488879407022094) (lf 8265042157312772997160) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15638012073) (lf 7969885229540465754124) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330573028832560971784) (lf 3416479) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 6420178589958019465240) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 8265060178308352278580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 64328208916533) (lf 7674737328758622568468) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 13959692368) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 15033172035) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 116559775957036) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523620447) (lf 78074452492296) (lf 8523620447) (lf 8523620447))) (node (node (lf 95117487743109) (lf 3440943) (lf 9076689904751377694788) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 900827140743299136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 8264925058224903012382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 8707836055084459556872) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 6641602564839673528336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556881) (lf 7084369473998944649260) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941739) (lf 114358739402766) (lf 1941739) (lf 1941739))) (node (node (lf 972878684850651272) (lf 783705504496336912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 9371702677753190219800) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 9371954895824997842998) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547861) (lf 135249997512726) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 16375611508) (lf 10134610055)) (node (lf 128105521160357) (lf 878307491057238046) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035937878814244998) (lf 112162266251316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 70925010329681) (lf 7674521149379438624776) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 87420906365067) (lf 3178809) (lf 936857582734803014) (lf 87420906365067)) (node (lf 1384593) (lf 954875284275494988) (lf 1384593) (lf 1384593)) (node (lf 59928551661581) (lf 9371810767442782191646) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 7231790286609372577804) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 3473761) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 7822230214356251344912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9371864818334892130348) (lf 1744981) (lf 1744981)) (node (lf 8523735087) (lf 8707800029585975410702) (lf 8523735087) (lf 8523735087))) (node (node (lf 999903581552459926) (lf 734173610880778264) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548461) (lf 7379517368183718068248) (lf 1548461) (lf 1548461)) (node (lf 123709622509769) (lf 9371900862525073948744) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1597575) (lf 135256306679992) (lf 107764488110136) (lf 1597575)) (node (lf 8412526040113757855906) (lf 11543273516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 94568603549726) (lf 17114325167) (lf 17114325167)) (node (lf 778267) (lf 10066550806) (lf 778267) (lf 778267))) (node (node (lf 79791760605869320014209028) (lf 3375385) (lf 8781713118765142343716) (lf 79791760605869320014209028)) (node (lf 11068532865973856010252) (lf 954855490918711336) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 827427) (lf 7969732104954111623176) (lf 827427) (lf 827427))) (node (node (lf 1225023080250851340) (lf 3293509) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 94567664025616) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 8264952085320225423400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621353597059760168) (lf 6789140486433576091660) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1253401) (lf 3178869) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 94568200896536) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002017000365523092) (lf 9371954891426951331886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 130857723298000) (lf 6125057704176870785044) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 4630683653) (lf 115457138711704186634747998) (lf 127556637229126) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 13423370312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 109962437656616) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 16509788278) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3260711) (lf 1062940780115361830) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 900815593925050414) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 6641602572536254922782) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3440975) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7379409277394614468624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 8265105207707556298792) (lf 6510223437) (lf 6510223437)) (node (lf 16040960235) (lf 8781587004781436207116) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 3441023) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 7526983234382605828120) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 7379562420672666271798) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403389523623988) (lf 8560226080294565445652) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 135254426697816) (lf 2617319431)) (node (lf 92919941079177) (lf 17046683715) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 98967723868206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 6789068426640514777096) (lf 6376054815) (lf 6376054815))) (node (node (lf 918813498284261508) (lf 3375413) (lf 8707800059272789360708) (lf 918813498284261508)) (node (lf 12953444521) (lf 963877535526600768) (lf 12953444521) (lf 12953444521)) (node (lf 5167996939) (lf 7822230222052832739358) (lf 5167996939) (lf 5167996939)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 810731505810817156) (lf 3211609) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 8264916043329066860560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101206673) (lf 7379562415175108132908) (lf 15101206673) (lf 15101206673)) (node (lf 15906726061) (lf 130851414065166) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269907) (lf 900799095143686160) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 9371720692151699734552) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 8265042170506912530496) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826975260759) (lf 7305793441184017317910) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 15637749897) (lf 918841536971112478) (lf 15637749897) (lf 15637749897)) (node (lf 44535120453701) (lf 139650057355316) (lf 44535120453701) (lf 44535120453701)) (node (lf 12987084341976450695256) (lf 675614719486377992) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938911371) (lf 3440955) (lf 9003056051943247773766) (lf 96217938911371)) (node (lf 3691421747) (lf 963886881576763476) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 8265042151815214858270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 8559955859918876213260) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 3162467) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 7379517363785671557136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 7527082325669036064814) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 7231799298206673846292) (lf 17114718439) (lf 17114718439))) (node (node (lf 319523) (lf 810737553325326360) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9371765728147973521432) (lf 4362592287) (lf 4362592287)) (node (lf 14564384921) (lf 9371909876321398472788) (lf 14564384921) (lf 14564384921)) (node (lf 135805995245751) (lf 129753378816036) (lf 135805995245751) (lf 135805995245751)))))))
set_option maxRecDepth 524288 in
private def p35351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a8c6c54d023d462e20c9140a2f32f5c33f50538cda200c4254e2b83b210140b681e88faf076420480f503d51f163eb87c50d8938863408bd788562f2e4bc897b122107de0ee81f68a0319a445c44fd89fa186428049978c9a1f3441c48b9882a2132450c5b310b7219445342758c9e20da0b4c835106e1ea437086c482c7058c00981688177080402386e9066209d411140b98176003c05c485980e202e242bc05308bd1de6010801b0cde0412283c00d10b62162061c0c30a0e0382045c07f011511ee3f5884b0c621ec223ac68110860dc64dc897084d725d4085c9b11141022e22085c50e2611ea044c6dd08b90016101836904d608fa001c05d00be018402d810f0116021c0448117000a40ec7aa8fcb201a0164166820308ea1bbc38a87112086000c11c83710215170e36682108217042c0f88181109e2f2c3bb8bd6800701648dd903f0006000412d8e2a88eb01648dd903f0406000c000823d0482096c1ba8ff7208e1b3437985c2800b043c02e805f00b6016422080051c423d2c7e382cd0e2e042c23d917b0cde10640fb40058882045c087805f00b6016400287791eae403c23a871710ae45ea3bcc0050112022c087805f00b6016423a8779202e1c3c8c691870952402a3bcc059132e1e547af447588ea3d3c168901688eb0b3c1668f5e800b045c044808b00be016c02c8003000200147ab900f059a080c38b91bb22f608f4826836906ea096c37890231ff21b3445c8723205e261c42d88b104260c3418b83191f1e414c09e80530b2a05940de8824800b0224043808b021e017c02d8059000a1de423a91bb132e3d6a3bcd19f202511d61018717059a3d6c2598267232e46da002c441000a0224043808b021e017c02d80590ef245e47a7918d0216402c25484750322060c5fb5179821e016438b9179132f45ec38b844110af042c0c8847a8ef31bc4044808b00be016c02c82b5235646348c584a9230e1e6c389901520361cf43638727130a215c4cb8779107a40728d5c2cd0e2e01648bcd179230d465e8d5823ea2f3080c25884a91eb23d4c45c9179232e3d3427b8f4904b63d7402882a90dca08828dfc3ad104946f620d8848a377080c3858267047946e6325851ca36f1104259870908f146d61808378a367014c0b251b1a34623e28d7c3f507ee08924b0c9b31309217e42f89610bd146b609e8198a357061c5e9400580ba017c02d8059068e46ac0028f4b1f8e0b348bd51ab868e045c044808b00be018402d80590006000481d8f55201a0b34101824104721bbc385825b207e38ae7fb86cd0b871c8c4c3885b1162084414a879b2081001608b80890116043c02f805b00b211048d5900f1c563d3c002810b020e07c400880c7231a402c254918708ea1aac2e184610a1a18ea002d1ab00be016408b900f00b63d3c8cf90130112022c15a82d1202e46348c584a9230e1e6c3899015000a406a8d0c4412341463602c919f202611048d6847b0e2646328d6c059233e404c2e2918da036463427b879b202946ae1a3811700b601648bd91ab059a3d5a8d5c059068e45ec38b805f00b646ac8c584a9230d46ae1a3805904061c5c11f917b0112022c02d82cf059a099c12d8f5f1eb622e47a651a9887e080402a802aa34f12b48ce51a592fe1c8a449c9b5112525fe8d189868fc31bac02a8460800b1be400280030d8e1cf4391898510ae25fc4cb86a90fc21de28d1c9b5116146862df84b108e9467e259919d8e12461a8cdc0510672059245cc6f10d96000c00091790e4603344c6821110c7218c45c51978afa465a8ccc2cb058e0f928cbc00500021b2c378872322ce114a8cac99912c1464e0638104a323110423a5187888211da451c441230d21ae456868110d625f20adc15b1145463e299913190ce22a24a0d13112814636379916aa3173d4c166900aa31309043888715109d461e38b8476a30b080c1205183827a064a49dc93b02b726ec4b8415582aa056c01551818c9616628bfc44108f545f6220871708f545ee1018717048121fe4d5887ea2f31bc48b546838c221a0a8bbc9bb127545d60a8891d112f266444b499193562642474c86b11d1271e4d589c6a2e726d448c51718e2e08fa4a9c9bb12a5219e4338940919726dc465486d90da24ec29b495b92f6256a432c86512ad45be48f896f116d45b639c84da92bf24644da895ea2d7001400086cb08a245a63919167923226d44c3516583ba0784082516387820d628b0c38107c20b5a8afc205040e0f928aec3f70ee220e28adc2492009451e1fd9146911b219c445811e90d321a44465159828a07da8abc32522ab242c470c9b711c1454e22184450c7545462b285b2a29f1104387807f08ed45361808285850a0fcc1f2514b81ea2cfa8a4c2c307a20d628a3c2ff06b145161d481d4a28705740eb514183ba06040fb513f8dce118a89ec8af227726cc45d4109821200640855139938a44de213891390d6244a46ec86b11b944d642b897f0d5144ce8968842a263266c4e0512f858644b64e088d993362362469c9bb11a544ae09e802aa25307740fc51278ad2166a892c909224726ec4515121938622ae4bd88aa937326ec4dc511f8c3214d2217c9b913762422216c6550d010efe21783bf08591a160ec865907fe07a2341c0af03ad185634286150d0544761c683fb0859) (ReplayFast.packedGroup 6 0x215e21f8856a34301fc8d041df840246ba044c43f0111051e0ef8146851b0814146423d840608f211dc2030475139622184e4844b080411242238402088a10fc201043d088610082208473080c11c445f887e117a232c43f08c911e622084788aeb11142ba421d840208720fac1dd03e907ee0ee81fa83e707740f94461887e118222ec43f08b926063898980800b01f400242a3840a0a8a8ddc0792375414e20d9052a2f702048bd47e1887e1f828aec64f22b94aee2888460a5730f841ef8378a56f00ac35b823c90b309940948858a56b05e401552b384ca04a405a52b184f604bc05852af81ee00aa948c499252108be37b81ff23ba08ba924c13d24914ab6365891f253d4aae4c3889302a14aa6039820304ca0b3411e52a7895e461a952d1d512be17b2951c27b025202c294dc07522fd25ae31383d3253625aa91bc499246d4a860949250a53f00fc91b529d80ea2586387918691771bd445d89612415453620b914ca53725ec4814923861a0592461c90711851d0e1268742917707fc21c88bb124608bc23583470b46066294cc1c7008a4a3a94bc4e30a390d861b083e4a47b0124262922a923f48f448f52958332008408352938d921c72948c03f238e459c91b44758cae11d245fc24d117d4a3e0398265016d255e31389570b654a36126809f23bb4774391528b81620044083436b84060dac38a823a847f080c11f823d06c246622dec7130b794a262c1928792e6252e4db894aa46f10dc3659236a50b098c8b8528180be1c8c93c9282a40b10e494047ab8f5618ec0a28574a2fb02048be45938b264812229c43708a5498e0ff822e8e8707fc37b926285471d0c1514695822202621bac07d04060dd434a5171840645c2941c031035e026a940c5a708d549fe313895792ae26c44b3517186d245c293ec6c92415263643c898d0e4149e64c68878a44f1fa404d49af838a49e24d3c07f244d2606220807f0b8a11e244dc06911352276325859a8fcf1c2423bc44100ea11da005c6f90e7a1f9c4d389af136a241c4c0889d0d52002c0bb498f936a263a93dc1c724f3011405b51df8dba477a93bc6690d21477e2c791de91f726ec47d83d2a4eb04e40d292738afa00fc0a852658b4e10e49324d1d8b023472932c24b0e064994938c34d24ad49be0e38045016549b62208709097611da935c20322e149a63fd837c8b4306e405b459d8b3a18ac2d052678ff61732231c43f08c54996923846a913326cc44c469f8d3e1a5c931c34d045d26b649489ad0fcd027e0ff809ea4c31cf43a8525f827205da913c709088212dc91351bb859a46ea92ec2b5020d491e923892885470b2415180c50519496e3f586c4935b25bc4d651eb840608fa380c0c1024e041a04fc70123d5027604e8001013d495621b803508a546b60dd91aca3bf10fc92a491985160f923f4d1df12311f963f486a10fc9496601a91d4a4ab014c92a525783fe1c0c11740058e16001292ac4c308c5494e16791baa4a3072c13d80b8a49f1084926c67103ed22fe1a6831b238a22fa925c00f003e1b9c2c68462a47f1bdc1a688bf23ba48fa924c33302c9491e4b788c0a48b24a491ed23d0e39490e3198518a4830ab428b80e0a47f1b1c391523d92de262a155c2ab2405475621b86d50af6114a2e7c441095e47522e6c5cd0c62173a451c081114548ee2b485caa4731ea437386c4a46f15f422952358dce16348eb513f887e44fa919c6ff0b5a11aa918d20b00c248be4c5922d813621de4b78876a457070403880b686ff1c4c03a847886fb0df41ee837ea453010c09291f6a39307f48e448bf83fe22fa913c5bf08f14896009800f032526660078194917f1bdc034822e88e71104239489b83fe04e40d1834d045e05dc45f899911350d1603d847686830d141eb8340a2e302048b85223830619bc2e545bd8b7a11ca910c629243f106c425419b83363e240d79024833706b40d98f90832f066c00d8196a37b1fd48de521da43a487c7fe8251204d487e12a82571fe548767478e8504a63a0290dce5b1d2a0c7c74052198402013410e521787fe19648bc5215a42a3e4481281a31f9d485690a8f8903563dea90ac1b1034a3f22909c13d02bd48462ad860b0d25483e1ea884c91a32454468520d85c6041a905c6f50e45482614182c2a40f1bac11252058b1218ea901c0c101b907e61ed83d50cd607e279ec0cd1e79090620c841d0481480620b8376a3ff04f40ca5133858620a489951fd819a329a4c6c907131908460fe8039052a08428fdc3b5067947e60608106a3ef0304070515983ba456431d51f584061a5638a82408d271a543148692a3e72714482c3d3122a24128f8c35923df26fc477c9b111dd15ae2b587b0a3db261c4d0c9b5134147ae1a7822ea3d3007436251e7887201b423549a5933226928f2c2030e221b128f1d13b10dd478604c88b19162477e4da8870a3bb44ec4c251db924626cc43751d98036008408251d7887e13148eac04908c51eb636287ad0c75474e00688af13662152213c3fd084d114621b8450a3a326cc49151cf83fa08428e6c0710165472e21b86cb092a11423d5c7ab0c75472618b86cd007a084a8e3c6cb09321c8a8e2c399238722ec4d988f6a3831f6c41a51b7827a05828d5c4dd0c8213ea8cbc1830cde07ea073c67108422132071c0e30022)) (q (ReplayFast.packedGroup 6 0x1bdc02f930d24c60bfc20193a790ba235416153a580f62582913d22723a948de01892830fd248da67ec58119f90b5603c82d4a7471bdc39153a1861a084a8e3c6f7238d1456027851508c105d6018849b266503c64378899227621c40ff934b069a04e4351822b01e205d29c5c6eb271509de028827692471b64491539f809616540b3514d8dd601548a6539d80fa0da48f5539b80a21ba419c8222a73325542d7445f809e117a9cbc6eb00aa11929cac6f5092200cc9c9c6cd270d1d1e3a3828ca72300d404d52e390ee4b8a34ac02f00b61a529c7c5bf0956451a9c6c26f0662088a9c5c05508c54e2601786f1022e4e1e4c680988b77140c28685b98b7616e431d5315a62a084a9c2c2cd0e014e0e0d9809ca7031b7425f899ca6ff015499852c580a64b124cec04f13394df649a8902a6630984998535b8dba4d6a13bc2770dbe4dee1978222a6f302048d3537586324dd29bbc6d908a14d963849364a6eb1b5c10952bb8db24aea9b9c2f116954dc62708748a6df0c041bd51b1a3620e6298ad31502a14db637e822ca6d70df41a68d24a6d3020411f53678dfa017c08a82bb0132478c116536589660d129b1c12d020d4d8603e9330a6bf4d7411f86ab0446088419482a123320f941b28238a6bb0a94196821ca6b712b423053598e2e08f29abc2a107c90abe19682aea6ab01cc05b51cd838247329a9d16908a14d460378125018249729a7c03f062e084a9a6c4cf008e09e4915534b80d20d349315349a63a261a97dd2fb01694d1e180841706f54d1631485caa687036c28d534182ba449a0bec17d028d4cfe03881bf016d4cf613c804700e64cc299dc6df04414ce6318868ca66f010436c9333062e4cd6490886304254cce2be8452855f0abc10e516f8db2473c8b78452a6631c2c36f914da3d608f4111914d04414cbe3758222a65b1bac110532b854e0882994c1a510bf48142d3885f124d4c9e03881bf01614c96023821ca6471bdc990d1af0d9a469298fc07304ca02c298ed1a304254c6e03a84bb01694c6603a926ca62f468c4c3871ea62b225c45a53138092131c05a522980821b34390898722e6468c22891cf09ce0a3c91453118d9a1c8a987c2d10e01248e0208453042615dc491530d8dee093c11652f790ba23b41ac452180be093c941451b8a3618b429052dfa2764974907802125bd4abe01f92f6a4bb1c0c036913b24ba08b2918c13d255e47fa16ac2d524614c2e847929ea61310641bd51cb930e45cc2a091ca82eb04e40d18174a5e71b2c979520580d64812983c67f260b23fc4b95303827a46ca980c71504794bfe184856aa5fb0a2c36252fb8c2202c297cc59508c9257e27891ca889f17b44af844ea5ef15f4227527da4fa3d3297ac64910614bbe363871ca4fb49f49778f4ca5e7247c94f52f186c606623a1c0690e854bbe03a8ff90a5245fc3879000a5db104421952eb8e1e45fa09fc13f07014ba64c38696a5cf1084972c67122514b8e4c58696a5c345cc4c391c6a5bf0d1c0cc52dd83623fea96dc157028d4b663648722a53f00ec94f52d78a4e3fe267ec6d508a5339e6738cfd02da3732673c17102de339a96ac17108d54b4e1ea8380a5a3012436e8460a59f18cc34852cd882607ca965c26d00e602d2393c26500e648ca392c3ad06f91a5e39386970e494b2633581f4a4fb49f47fc52c780e6099405a52c58b2a44fa961c07523214b0603a89baa57f150c5a952bd8ce207ea8b0c41722c14aee2798450a1273d340898f04a11f459c958508ba11e424c24a908aa5674ac4365803f130e45cc22952b18d961c82951c70f08f14a7e27991caa51b209c3d48824a4fb149c7fb508f891211fc8475271866e165a932c6e308c148fe3359128a47318c42cd5233859e48c6388823ca11b48c4848847f211948c62498487211546ae365920aa3131b1c38f400d912e00328a3c71708f126ee384847881e303c428347aba2a61eaa11fc263047d26de2489230936b1bdc94649b380da49924d8c24d247d26ae1019188933b10fc95d499b80f24aca4c1c043256125ee03792a292f3123493e469f80d21a7a155c127055525be21f923892db10e4919496980da49c22e1c1fd0b85259e29f91aa83cb07640f241eb83b207aa107c1fd041d084e0fe8212889b10dc226444f886e113a4b2c385228d07b60ec81ec83d307640f441e783b2079a115c1ff045511ae21c846a845b07fc116484590522112420c829108120fe414883e908720a4421491589324a7a09dc915027523d648a88f4915b2454456488f922a223a4a7c97b12f1250e4bd894e926f25ec4a1490792f624da43cc90710f121864b78860925325bc494488392de220a49ac99b126924be4cd892e918f266c463488b9336222a496c9b11259238e4d888e2918b26c446248ff936e23fa42ec9b710b924ce4db8932920326ec48048eb937623aa4a3c9ab128d21f64da887c90ab26cc42a47a7933a1e9a354c9830d51189e4b6862692c7259c313490392d2189a480c9630c4d23fe4b2862687a7240c1e948fd91fe0f4a448c90107a5217647e83d28277224409d400d90ba003242ac85500192186430800ca4af1c3c239520f80da495a1bfc44106fd0d1622083448483080c12052078402481a108c6d304214726334920ea32f07748cb47d78cc61f5a8d7c2532391) (ReplayFast.packedGroup 6 0x50163ea9404aa0f060420c8376aa0b1f3c419550387e2104ca2147718ee209d2a80c41f0f062122a7fc6631096211c1fc8773226207aa92dc7f124b553f6210867101ce212c3bf925aa57b108495e54f987a20feca7c8424a9f70fec141842507a653e61a482bca9ef011c13894328563013415882248a271424289863a86bb00d436589b70dea1b2c9058035130e26148b991d108a61764a55435b86ba0f241ad42418e2e45fc337824103ed53d601986cd136d4c3602f930c924745cc8d18922a5f3014c97c54f3898e1f9aa78c0410db2114aa77c071027a06e40cc5247a40a491c9a554ed863e084aa58c6e3296153ae8ee822ca9d30d34117533580ee04328a5c6d900824cd25b3d14b16cd4cd667e831f2669473e02086d9239d529613094d4a3d3007c8f4534f897e5292916d34f035a48b445b53b18db24ec29a7c6d9269d539e591814d161105de457889902ed539636593a2a9c71b2c22854e189525292a6ac04d29a9537e0289432a9bb043409a54db809604d2a6cc8191069535e0dc80b0a9ab1b941588220a8670aa4a19538d8fd24a0a374c6e9271952a62ca94a8a62b1b5c18f931490e721fc43954d3916246baa57c6e7295d534689e91cea3c347848e754cf85a204220f0c6390c5e078407180dd009e1462a66c24701314c2e37e849504924c2aa65c66503d55326363824f0e41531e8928428a98b1574084535981024d62a61c90b08494e2625186cd04aa4e22006c00d02a113b62768900a9831fcc2e349b3891e26caa5fc1a90b4e4ee2a51c6e300921304a5151ab890646aaa5ec4af274952ee37a8489261552e63e08834a96f1f043d854af897a52ba717ce2f090a38caa42c051290952d62d194aaa96727b42ea89e8a96312f428794af8b1a11729cac061272952b60299212a957018423554a98672059aa53c43f0882135aa52c6e32947143c23054a1892a4c2aa4fc24b0366026aa4cd499042152762588960a93701740d08094a93322dc43b93aaa92f1964a34525f8b460d1c02e81a124bd5256385823ca92749e495851e3a3c60262a48c3ff0851523e0b781e6a38319341fa91c0a91b1c5ca45c081229952263ac87630d89521e33787fb0322172a22cc8ef1219063e2a9845909b5062e0c5818f0055521619c945ca907190427f47d98ec21d5c36247c78f8e1f643625481811a048aa3fc28301de44caa3ec4190cde06440fb547b8ca6195c6f75479883206040f954778cde060c0fa547590ce2562a39c66f030607da899c40b0eee44caa38c419031a07ca28fc7670a3d51be076854703d6056c30a546d823e223e447897ca8d70244091546983d60a7e0ad867e85370a7c1e1829aa8cf195c32c8cf6a1bb4374767848521dd51963a084e4a8c717e49fa54618cce17e4346545f8aca17642c3509b8c061a4a840c3eb05393a8e751909b049e4202a2ec6e9044913a631084e90b09516e20f94598fe619b4425429d85060a72a2bc7670a3151562b28900a8a708c41be544f8f06513aa28c7dd06f1513e20f884c937f26fc420544d8c9249daa25c649106d44be3bb912f1089512638a823aa7f30fc432493f91069511e02280b4a88b0fc49de5443877210caa20c3f1106d07b6332840d0fc607b2a1fc3ef075e10caa1ec079047150ee2068665108550e64718322a86f105421954358cda22e2a19c6e5044150c616188dd0a69460e1b4807d230507b60b98845224207b2a17d427058550b61d88432a8571b9410f54298fea212aa13c8ab11b5509611482bc8bdf19142f7542387a20c8aa10c3f127b9250e3b3827491cf1ddc4224623864a237c47388fb1286188c2c3541f8c9a0fc49ec541d922624e2a0dc783237913fe26e84fea833183c34954178abe1a42a0ac23524011d6e3b2875b0d89504e2008840a797155c9e540d79386253c29f867a81a7035c06953ff87ee4ffaa08c60f27e9503e16a837c81a7034c015540d8c661472a05c6e308c550261fb86491069501e26e84f8a80b05742cd54038cd21a3aa00c8ef114d4ffe32493eca7fb1c4411d53fb9372210a4a8c56d028d0c9e4a888e9064d4fae33193eaa7f310543348433101a212a9fbc22906ad4fd62af8692a7e719249ed53f189ba14d29f7c15d067d4fb63b48836a7d703d40f65131a26214d2448c2ff0452224446c82bea3e720a43f182ff23e54f9e20793e6a7d3103c1f893e7874e10ca9f2c40d108244840f549458e2611ca2d5c0f50cc620a43bb8535127a251443388ff115a27040f685ab10894f8e33084dd12814f863bb88429283210c4a08534a7bf254c49853dd8f9e20d29edc6670bf21a3a9ecc7cd106947ce8f98844a7af1f8c42053d585fe23ea2f7c6670bdd4df69be84f8a7a7180c322868e8bdf17bc34748dd91ba25129e8c95b13854f3e3ee8840a79b1ba410f53cb89ca18ea9e4c59b278f165c932c05324c94f16028821ca787219c29953c18dbe087a9dfc07f23214ef620783a50865463606680eb03d646349ddc88b11514ee602f848f0e06026c8ed846a8bdb15f42f69195007e247499953b7837247fa587cb0f01ea2c2a9dac6df008e0882960c4bb25814ece9ba831923614ec60d6934f11620272895c07722554ebe381822c8b2316448cd53ad8d9a00cc438886f234644ec2e18213261a0fb414193a8a757026c001809ca753))) (q (q (ReplayFast.packedGroup 6 0x91474055f7abee09341258e8eabef404c12b8e82a51701bc94555f58bfe575aaf9c40b2b8157c68548eb104a2420aae0c7770cc257048968844abdf0c043fa8378abdb1dcc42655eb8e720a02af4c07103314ff69fe94491091579e03991eaabcb23ac44f55e38fea5432912d225264d45462ec9150abc3234c47582bf107a0d5aae0c7772b81577e3fd819106f557760b68358abb7199471555d9801e08e2aebd44922f608e403e85cc9dc33a941248ee0ab8303bc162559d87f60e34214435b82e21f8c1ad55998cc6546a5fecbfd072e0e346954bfd97fa0e2c5ea49ab8ce210844d5545197620e34644514985aa0de2797c67101ce54340fb91290ee61f740b580e922913cb6401884e860b0edcae19599060a0c0417195d2860b5144ae0810f2b8656643aa80e3194e316c64480cd05c650dc3b0874b18b6295452c8401188e574c1c582fd060a548ca76890912161e6479788eb11963cb441e829b04920d5aa28c10f2b865704acc875501c61d4c1fa8401085624244dc8ca718b60334aeb8301082e56746188e092a0a4664a2855d7ab82570c3a98401085624244dc8c8927ae32c43e794370bfe57563cc8826ab33570cab383f5128647046368ca718b632b406687cf0e6a50dc413874b0c22420464f88cf0a965662ab3d5c32acd574e1fa95d18f9e50dcae7c7612ad51d561fa89428ea70fac62d46998eaa1a643a943c3878610923acc75926e157363ea815d0681572e3868806ab931844ad755c787ea1f3c41a8629289d571639984d8ab8332d43e783f5106a18a43159437076e1d843ab95c0ab871da4a1b55c194b2295492d8847103e55bc38286c4842f1f4c10b8340a9fb039c3bd94fcab7f550cadec0ed111951ae2a5946aab77454c0b455b9842a0d02adbc0ed1dd556d6abb8424ab6703a415e55b1aa46316aaa0c7730fba55029f0c66127c1070e0e181f6ab5f1ce441355ad8a96112427e55ab9116243c21255a98856569e48491232a8556961ff9542ab4744840f455a1883a465a0bcc15d060605e2acfc2072ac9567620b818106f619849e7540d8c525032acdc28707c95666224890709f9554e3329552aacf043c17d52b58e66559a0bfc17f2569565e03780b4ab2b1f4c1a0488d911a22a22dbd59308d218842db49518f3e1cd417d417982f22542ac9c54508d214caac8c425224a07a2ac7c1d703a201c405a558d881207aa1afc2bd07a20d7aab9c1012ae53fb68598fed069a432aac5cfcb1f9a14947e9553f81d61024a9f558981d24af2ac3cc6d0452311aac2d12901825532ac1c93712211d961f9876504320acaac0c07d047955fe338918aaafb4494215557b88aa146aabcd32d0b394b96271954c935726ac03c92e4aaef242494ad1230fad3066a8687f525290f8e22b929a87c30f841ec83e325f92f1660c8173178955d61f083d9067955ce07f802aaae3054c015515983ee45640cc4dd597fa37540b78ceaaadf0c143d8556d806206b412b89b6aad70cf419f8051044155a618287c308f5559e3088822aacb0c0c01555638fa6207aa17c7d7081250baab0d29b001e01248bf84d883c318bc31c81e10a39557e8268ff90492403aaaecf4f1e9a09247ad52fda2be4bf41f2555b81da546aaacc3ff07f633aaaabc04d2675555621f844109a1554e07581eaaaa32644459554fa98e38aaaa6c1f7225201dc083535787e60ca49ab52958ce21084a8681f722521fcc03b9294aa9700840cc55498bb23f3a94dc4db25361342aa3c0730471551622a8518aa8703b433181eaaa8319c4210884e8f0f1e1c36244ff8a8213faa9fc65f03d554f60749128aa77448c4848424aa7310641f25537850e1d22995c04d265554d60b9865f03d154ce0ae859caa630e5c1df552f8d8a54a4a96c23706f154a63f787f90d89543e16188d312114c261809308aa130334a4054ed8efa1e0436240f180d203c28c6c40923194d7e12e935e88eb20a423a435d89060d72923c703248d532637b94c889d31864274546f8caa51baa4fc05f293d526601c9498a46f126491b53698e2e4da29b0c26126c1526e329950e84830204120548f8de24bbaa41c6d729d9510e1f89442a8ff14fca4153e58cc251fa9d5c65f291d4e56018949a8a3f193c28f53338cca4f92978c02f2755471e12691c68a43129429052bb84aa4e52920c039257545be020916e905700fc999414382864bc20edc04f248104ee0ed813a8f4f20ac3d348bf834622faa82c6652a514f5e20393d6a99f1824a84543787ea54129c2c07927094ede09694cea6ef01049bb53af80da4eba92cc3f1286d460e24d925899fb00fc67e41bb8376460a9c7c071276d0abe02682aea6bb09bc9ae496d80fe4e3a2dec4410b790aae02582aa80d701ac4b6523f882648fa158c6e505614be637392f8a65b0154996544b87e2512a9dac27927694b4626392d0a28f02048a3520780aa481aa95c41328e5508ea118296aa5310344205527846248029ebc65d27ad487e334921eaa4b191c2aa868aaa470fac212552190a2195c33f551f8fea0deaa8ec78301cd228645081e8a81f19c4210884f075a0604a0792bcaa3707ac9dd8120801b02fc01b800caa33197c0b781e8aa2f177430a55158cd61a42a89c67f2a230dc4420550f8baa4542a86c6710842212aa85c4dd0c86189aa84c6290c62) (ReplayFast.packedGroup 6 0x41f685382471d713a86842907f04963a825a6c54f0a922d3274fd0971d3e092412a8eaa9d3f3a7c127907ca12f425c76a824721695ad60b78fceaacb457cab283e4ad67253c34056b18cb20ffcb57c68102b607aaa4bc409292d226e37e889aad5b153c2a68d969a67153469953f788064fdaa34c65907fe51a25a4c397071a2d22b55c6530b5d552e00c954aad53006c0078166ac231084b08565d8c9a5972b53c283057d5a86996942b2d0b486428d567f8f6659faad3c2ff2d013756ad39522978b2f146ea5623880a5a12916c03524593426b3d96a10d89089637282248207040cb114bc59a122f123dfc7bf1a56347c1c28d30842f0ed410b56a58842578ca2c8198ab630fecad855678022559ab51c011001e0412081c0210036040ab50d1e9004a040ab4fc02302095a76204951aacdf1dbcb1ec7cb106558460ee915f2c21198633080ef2cdd47be20387e32c7a47bc9fb569b87760752b4cc1d91861595e326859682f705ecb2b5139a2724f5ab4bc4072c79554e2059552ad2b082c8035693a79a50ac419569187d20c92b47c9092c5d5a361f483eb1aa55a2e1f4842a8f5b1c4c3d652e58c664b92b44c54b02455a1e0a6945ead0b229c47795dcac4b0a0cb125683880a10346eb568185060fb442e55dd85fe0e24aee566f8eee59baa93c3ab2a4d59fe0a483248747103c1d184328ee30fdc3b854b987ee52e2b3ec3852a7556c61c295b0acf7008c00e8102a4771fcc91d48d587120d6230fc2c32862235430f885ca7ab100c9ea567985fe0c8aa00c401280115ce2b987b0acef3c5c78685251e1d58f632e963caceb1f348ae515585fe0e148aa5673829a32b2b38c5ff0ff620929ecc64d27b159be26e85410a6959b608381faacd705c48f8523b8be648eab34c7671061599e1fd84011bad59961d58378a87350e447e5663887e110cb27851e8a27144c2cb476d8c9e1db29d5c0ed27554cbe3e6932e8edb1db4b30c7cb10613cb620d8f2cacbf0f5c1bd56558f9a5952b2ec7cd10613a9e20c8ea6acb718242cb5659870a375ab2bc3072a4d595630488268e8f0feca9142d385a61d1ab21c3d1061e0a5ab20c5d3036947c620387e323e24f5aa07c7f5281d1b86a3c81810dc2541ab19c40d2a850b1e36f8222858b0b1c95c42c1858a0f2c16056298ff6061c93493592c0d55ee2a9957aab6356c44b255c7808e074aad8c459084954d63c980e6a8a30fec2145415880a54d2997c6091041489602a932ea2ab10948aa8322a3fb238c45347bf8f7e36941c88dc68f7f0e1c1c58dac8823004c00d80b0860b008c00a80de8593505481342158822514416495c323820c041fa87cf0742574c19f833d2a4e08548db42c98f9e1efca289225083a07741fa95c32c5250dc41a91fd0c5244a418283b50f320b241668f1307ca3c1c1948f050492311a182d4510f9e0fd4ae19629060a56c4b2182e317f90c1618295b1a8a2489420e87baa44b5144ae387cf0f7e590420883f528a2570cb1491fd05c62ff491295592b6224248918c31176232d4aed8c88a44b2ff4784810f2c66595472892251e05595667a8c0702da371a3dfc10f2ca91eee1fa942c88231044182c30519291a6e3df869b0f755956ae1875501c51046a28841128851e1e1f582988f0b1e143c35653867e014419e56518032003c070564f804a005c06e564d8cca10340f4564b87ea1f6c32688388087010c96354cb881a532ab24c4692079591e30884daac8b569c2125643821e038c8fe8f0897fb2ff46e38c07071e34c2b20c2e728a158fe1fd84249a1305c40b68d088be317c42b4918188aa4602a00d13910850d56a008354ab8b1844ae2563d8fc62112b1dc5690be2063632584550b2d06260c68189005558e62029542ac6f0fd49ee56359d1e3a0c1248e80ac631084ac25567801e041a8fed1fd18b51d1e0628746a8a35144b1883b52acd58ce603808d1a6158c61d89450ac23193c13a875d2c2156260b59588a7a34f442d7562f87d610aab16c8a7021606d2aefc4192bbd50a620d9428ac5710641bc562780fe0662b12c40b01de1ddc33085412c131374a185539860254e21e9c3d32aa5570632f85d92c110f4e45583d2a25f1984897556b938621129ddd3bb02315146ae187cf07ea55ac64a8305021e325462d8a5914aa20cc41a864f01c6329c0668f090f32589ca28556b8f9e0fd441a8629106658943e783f510661d84ae18c6d196a0bd43cc8c472ad60c046448229103e102c3ee95c0ac53193c3b38838ac4f1d5c3b09529103d58963c788b8ab730564adc562380ee064ab10c283052d449e2f99126ac3f19bc0fd561d8cb645dc4a986218a6a18842d955fb8c221ccc4134ead89e24dda753c66f032207ea370d5fb06f51b6e37086db0f3d3a6e7538e9b04a63ab2b0dc77f109157deafb8e852012093c813561983ae07342ff819cac2f1504b0956158aca228632f88a0ac2703bc08f49418cc225024c4c991131150561249008830b0614a0a5611aa1a039c338870d2b75583e2098432ac1b006411c560b8eee3d7a3e1c56f0fda1f0cab756098aca22821a7d01d069e40aab03c5ff0b9958162418ec4ac070c041bb560181de3d82affc1f700ee44a2afec04301653b867708eb0abf71c5403c823cab47197c20693d702e6568aafcd5f904a2092c7f855f99d06)) (q (ReplayFast.packedGroup 6 0x145e122924688ef01c402285a0873322c49ba420f869a0e6447b820f22761a7a107c8f911ee268489d9726801b1cd400640db8d421ef2044d1c5241d003623e872d10121c1c407800d002e003c00a80db00a601241079713047a47ac28b95290f2e1e4414593710e925b94044420f901e5cac00680db00a60124404881100aa003c383820f0f3a11dc1a0847d0a2e119c4c0847903a61fec5e68bcf21965c742508ee906323a9228bc5170ed643f4245910c8ed7123c25090f68a2f3b7476984871d9511de23b8edd036239c223bc1b3035a3f0a107d5f10496091475240db801a003c383847d101e1e748c3820f21ee436424990fc801b203c00680db0f3a11dc7618edd09263b4a23bc4770942126c8714477a1d2125c88640db901e2024396972b001a036c23e846308c2192c23b8edd223643f49bc8981216e3fbc12581a7069a1e6428b853b2e5e5cb484c8033276511de23e880f2e56003406d8477094206cc28bc72d08c61184325972b102220243ce879921ee444cb97898126f25cb47f690b329f63fe412593b288ef1cb423184610c965cac4048ee91d964de44c08eb11cfe06ac034834d0f3a1e643c9972f1dce5cb437e8ea5063209141cc91c324c5036e06d8487091e1e7476940db9dba122cb9c400d901e003406d879d041f083c874847f2219083e23384872e51036e006880f01b6436487e84930f3a5ca206dc70708fa11da006c72d08fa118c230864b2232036c006855905e2083c3cc972e841f2024882872d0e0e1184006855908c610fcb9593b5212a083c12290af00e64c02107c3190dae3ce401c864b0aee4dd445a89a50f7a1e8410795cd016e00748f4948909c21472107ca931a22522414a9102801b1cb423084632e56202498d92cb262602e4acb90af1ee6441479c805900e2067c7f4834d001a4ed484a8039048a4eca006d72b069a07fc79c864b0e5a2024407876b001a091484a82c70f3a5cd2006c19f220a0034111909500724eca006c19f0aee0c341f9815d27de3ef454a81390019036e88c80db2e5a425206dc47d22325cdc39684610a2e5cac4049579051e036c98d92cb262602e48579105220601c40cf86cf06323fa4107834d236155e623e91192e6e4e0439684632e562024407812f263602e488290f72af20c642a28b46ae6f5cac0979736a12b53cc84a5737a6364b2c85782452e5a425288cc80f2e6e1e7488687930a4a4462b9cc79d22195cde243879d20ad4c061749300ae6b147431b9404ae6701bc05957318e6a4c4ab97c72d0e0e14744a2919d09c21fb48f4555784e6555aa66c03329995cb6153932caaaf0a9caab572b902240aa8f3c70323cd5ca6871848121ed5c9e3de86a126955c967f99009048e3a12b91c9a50d355c8614a8e90ae3f10840fb571da1fa26049358fef069a42dab59d6b328255c6e0b88964ae330f541eb8981228e0dda754c2451d514ce632293390b2d511eb549446aa23101c32b9510ae2f08a480e57158c96165a865cff922260c648655713a28e1fec93552a58af64a92b88c6450b2e18c4347570f87e220caa2fc63f0ca6517cb86d2870cf95c2e0b68405053d5c261dc95faacd70bfcb3553ef86020e7c9f756d78c7e2cb4b6b97078ece5972b82c3f112855c0e20f8848ae03082c7fc56ffa8fa2c92b37c079292957be2059512ab930e84af755b987765722a7ac25529e9520e1fb966e82f70ea40bd4043825e010a1d9c3b32b714f8620593e08ae700f4a41430b861615caa7dc0331ff14ea612793a8a847236ca7d53ad849e4eb245dc06d117522462018890a5bf01dc96f523187da508a8f9c40723e516ae20685aa950701dc91849f7950617744fb56fd994a175465156fb880e360a9fdc65727f619fa6c5c40107fa0fec6c5557982ba1f54abc95ccadeb5bd457885d515dd5be630885ff08f157361db95ccadef006400780e4adeb176c2f08afea56f080c95b417d82a605f2b79c6570cb2194c68556f18dce1192b77c0eb292d5bb61ff9518ab1b03acac656eb8032003c06e4eb59d66120c75a56cfad9a5b3ab74c6571c415b3e75f96cf1da95b9e3558478adcb18dc316859aad675acc4e15511aa221a029fdd3fb12e15b8e1ee83d506795b8627b8f0eadbf184426c56dd89aa10fc22b86c4adb7100423a40c5818a0f92b6cc54d0a9e3262181c56d06055b5e3208b2aaa730774a9c56d583662f4ab69c04f08c55b36b6690e5090a43e2b68d6cd1d7e5b3e2418ec6ad9b124424e90d09a67190431f8de08ae3190431f8d9a82fb15c40be4b918c8218fc5c84b4d969a34cc5a556cb8fc2117442b86e706815b26892962ead8f32bc2f18bb2ad8b5b1460185dd1bcd5b162f185d518095b0e2f18deaad83190431f8ca295ef190431f8af6aa27195ca8956bf8c9e1462b5ec7610ece1192b5dc20104060a0296dc65910d6079a06cc0d900550c0e18192da82fb0c0c0be42c985923fcab5cd01520c609247ff56b79296160aab8d0ed220e124476650a78dc6117284bc0452ae202da842cf512046044c784507ba0f6421478781111d15421608981151ca141fe03a8047016941f60ad81e8a0f73d5c77581171cad0a7e32c829f03d13a860668c2a9d3b01a4a744e9b9d4241ec74e824904aa3a6a83dcea104ae093474d4e9d9d3a093c83d4ea19d4241f412282511d35) (q (ReplayFast.packedGroup 6 0x5dde1fb876910654fb61fb93ecaeeb0ff421257738ab25dc63278442aedf1ccca53576d8bca024c0db4193a8b210842208029003e1114829866d0fe6064c2e8576b9216548abb4c283285f03d4a1757678f9a167aba1c6112e85596e0148017087e11140b3815f0f9a1934b2d504987de4122bb2c81510323ae21cdc3ef07355d8e2109472aec31f3c1fa833eaa3f0c0420d951e9d6b3ad4248849d21815d7e2428e8eaebb08c4a29880f05015d6ea8e84212a99166621f84450c9a16621cdc30107360cfabacc3010736103c1bb5049882650b2005c4412092002c2419068aeaf25cc4999406aeab27d4528816f1429407674c824720395d163ca80e6ada357e4b924a33946629849eb8a50ad3b03acb4e55c987220efaa2bc67f0d025cfcb7a520d8ca2195c32c86532e89445620d95c8a217153434051098cae3b2a883c3710cf542369ff8a208887110c21f94569ef309e41114f718c92110c22281dd21193cee349800d0ab628fa55ac01f002e02cc17980b68927060c2e4400d892600343ce8ab508823cec24c903e9e77110421f902c956b10fc240848d2065124e0068ab508821204249903a956b110421f800d205e121c816400d887e2ad479d91070e6a003279dc00d0e6a3dc479d8f79156a1e548844f71956a120c21f8f3b1ee21e5429790e6a21314bc88a508d8cd618ea7bac41d28e53cee00f96d102560034012920c956b110481e400d802e1ac40068221003e5b4423e8ab185e202d2006c441207a005c00f847d2da202d421f800d0266441a006c017003e11f4b6880b5087e3cec0068129025e1e4c3cc82f127ea146c8858ab5156215247ba400d88fa005c00f800d2da13cee23e8017003e5b4405a81332da210fc846812f0f261e6479d829522113dd62978f749e773cec23f8f34a11b110421f908d1ff1441ebaa90db0906441abaac48908fe4392885d10b08fe439aba9c16d02e22a1ab66d6cd091e129424d90d2ae9b12042468ec0ae731f34b2bc43f088a595aa60c66d29815b4621f96d12e9a123c2409739091a1e74760575189323b22ba6d6d12e725d34220843f094a126c3ce90d2ae9b110421f96d12e723aec24c879d1d915b46ba696d1087e11043ce96ccae9f40c481e84851d195b46220843f2da23b543ce974d888210fcba68ebf1d8e11fc766574d888210fcba6848b092e4342ba6c441087e436c24290ecae97110421f87330c2202ac26b573b8bfe488a89ec41d225141de2929070886b03b453c434fae76110482497470902390c830400d826602d2005c44120925cec23e8435003e005c242848120ae418474c800d102a206c83c907720561b543d1834f0f221e5c05a80b7245641cc837812b033e3f647b1806306a216b4005434fa056090c13c826d200e40741a78041241e44f49ba5749888210fcba4902d091240caba4c47f092a40faba3c441087e40e423f9048ae735ce4220843f2e8d581624e9604ae8f5d1c75d84871d795d1e24984811d895ce624d97389d870fbc7614e439c86415aa60c441088a5302ba2c441088a2a1ca608a8aae87110421f8739015e135aba0c6550cfd5cfe29d937aae7b151c4e94e439c861a1c3449152ae7710fc81c5739888210fc250848f219d445e220843f0aa6134a884c4412212445c29290faa55b1ccc05a4957893a1b2c4ab491fa53e125448f43658de61264956436186ca0d82b9bc14d18855cd603989aeae5f044404a572980b604542518098ae4f0174b9352d5a276474496a9262a3c3018401991e0ae4f00cc0d38251013545d62c08cfd063645d2b8ec66b0d1d5c4e3ed93eeabe3012489f50958da24252a7dd4fb20b2412c244903caaf33d647ab86791ec555aeab58fcb0b52411aab5c5a70b4a3f5aaaac5271ec1474e09c91d2a9f753ec826848d207553ee24f8487207d1a36322868ca9d72a2407a8ac2a9b7010422954d78c923ba28f6d1ed0d352626363871d13121a62a54d1f711393ce679c9173295144168828986a953261c977543f80e2535aa09c24f00be39fa970c2b52619475697091d4a7bb12d4099907ea723247c84a52f38dea4bca84ac03b21294dee3999554835706ac42f5313868e168ca774957930e26144c5917323a221dc4ab53018cfa25c48bb866092af1bd401a9255223252ac22885650cb613743218956a4f3018401881ad0135104620881648a5714ac48051f780a24dea8f5c4cb038e470a8e2c4dd2609470e09980b8933f0bc49964009933e268c89a887f0012034288dc0812939446602e81a71fd1444e34b92791fd1443601a895ea20b263c3a742b186720ac2881c6cb093a495287bc04d054e43a609391f68f5b11043d650d98d8e26da865c055295142ce0178117013111ae37b805f130a262c89d91d110ee483c23581711fd142be37b92d8a12b13dc2284fed8c124e2a7f4c49d27213f0e2df93be9f7b1fdc2e34f73836217a279cc6cf0af613c42264ee987e220d2773c01909c93b76039804704be02d2769c6890b713b2e42894129d870ec49764eb18dbe09cc154821e9d4b1cf414a87509cff1bdca754d11ac6a09541278ff0979f0114a6d4a958cca102c3eb8777115655aa47cc3ff0cb2388247bc0ed0a8e5ac2458c3f50c924f723d0c421287d1dae20a884a8d4319ac20981f68d3f05b471583892c59168601a86d108a5) (ReplayFast.packedGroup 6 0x431c220801f002e10fc88f8aad21e2437c22282f9016a27842428ed0888b111413f843f223e2ab486f844121e2431c76882f3090a2782556c799088b431c00f801705ea0be405a8445147d27865758aad002e00940708f3d13c1447e4f3874b0f3e1d2c863970f102a447a863c2f9218d2506205877701de2502506c64914192ad624484a31d75283679d91850d0e156c3078ab5141a28fa8c2d18515ab2b54906c9e7088240ec7aa91c58a52410a8c2d515003e009417c810495ab279c56a8e378a4e14947af4ad59eae279c2979050941b28348a949e795aa279a540d27f22a1279e4f38e3715012a1ea1d88430cba2a1a4f3ca8113ce29642af944ca27b2964846c60f1e752a06540908d139d0d3e79d834f0c162782846c54114892a06012801701be279c52c8a81139e29144f38a59019a4232540cf3b1e1e1a243438e0922a5279e3b98ad51c8e279c540977d222e28e288fc00d147d38de35d86b71c6d445e42896da93cf064c35d86b71c6e279a861c53f2185279e56a85470a7e279a863c441003e005c21f937b0e66135417a92faa187150c575505d8bfa4dea7bfceef09e63dfa75ed53b2dd9391e0c98a609c6f0ba43c44e01a192430c24190c695ff1e5482b4a8183262a0256ac7952ee12a0635d86b705ce1e2253fc0fd227929d62e9937a94e713cc2788f1494df0ffcb178a2094cb0ff42154a0fa05e5b848274a0d888210fc7004a018cae196454549f9911a07aa4ecc0fd25cd27261d594528d875d24220843f205e40ec241904c8c2f185c45044eb89d64c1a005c43f001640e2291c63f14951116220843f0a464374241843589223af20c9c6c3088a064ca6089d90caa10d44f68a870a8e03b41ff81eb224625c44e485d30c1219f431f8afe93930ffc0068af113925dba4ecc4452eb510d60c994c1088a1b0c21a89d908fa19d4220854308d240eca36856093b327643088a3e93b3110421f973928da28fcbbe873309a25dbc29d808503b2194c4ec94b313d2279c71b867d0aca47124ecc3ff0ca6556a4e9c0ed13930214a8d4523888210fc867960521dd10d6222973d13a6009400f8105032653040148523086a46f40ce4435888a009400f810513a65cf42918193088210d44e48fcb1e9614bc7e949c994ea1b0c2228025003e04144e9973d0a46064c22089c9289e540431489d913f240ecb1b8a73070a4084406879b106127e62d384690a5e29e4308905c93b311047aa85a708d23d643088a78939329d435b801f14de46140778f4f069a08a47a883bb14c9148e3c18a6f01de1e547ab4435888200a400f8017004a46f43fa83ad0f060df453792b701de5d0c7aa846914f1064e22286c30052007c01281932cda065408284350a4627244e9973d13f2276453780ef1eae3d2c0b88795237a29d24ecc7832a0246f44098a75071a5d4c7e449c9acda009400f8105032600a40ca844113b205bc0b989c9140203b43fa8f550b5a3d824ecc4411f963d2c29780ed01ea3f4c3c189d88a4710d42e984452cda009400f81050caa1b0c0c98029032a283c4f68a870a8e03b41ff8f4b03d65d4c454912315aa219c4b891bd0cfa1dcc88f44358d86064c222966d086a4834b9c853b001a00a400f8195004a148c2a98105141a2a045438a7f0c7e17542b284dd1c6e38d4982867c941b391c4e48a0d141e03b42ea8f589c8f391c2ee96b49c8f27b457f80ed0bc63d62291caf1140e2bbc53c863f2f0910d60068445003e0094b3681052af24dec21a89e0888b391c014801f2e3e391c0c984450caa1b0c2208029003e065488b8a51149627d450a97550aca07641ff97852a32388c7e588a50a4623fa222ce470052005c21f84450c9a1f34bbc4e479c8e5bd630497389c8f5d2ca6096f52ee65df4220843f147e29445258a450caa150c234856509ba112433e8e471c8a4c12bc6c441087e13742248e47120153062ff94c0af1724d44bb571f8ce25a94b8f578988d214c2bc2c5dd13ba5bb2b1ccbcb0851529e0668f1ca8db5dcc3b89662a22f18f4bbe97730ece598c1fb88369ed318f4221977c9c5f14fc3404e019c5e380256ec42128b11b0ebc286c295a7448ca0a4a9993ba1f5a361c6c3139e5e24bad8a99142a1954012801f020a1adc358801705de0b9c110823d14360b9c0768ad32a3610245134ad395a63d3a56cc79d1d352b4e123824f1ff21e747b44aab848e3fe254cd75b0caa009400f81052f12273c3618a9914ee03b456e8abd15a6174c54c801f002e0b74555911715b251b405a8ad70122395aa36c5531ead445e32080cd28da19f2569c6c315322b7455e878301da0b745559117110a448cb1c91bd15a5445e0068ad70242047c04280cd222e2b6256ec0ed088210fc3eb84092246546c4b88085011a02445018ad715ba529c3ce84d295bb174c303867d0c7e2b72bc4c2f5147159b6014801f004a19c4a8e84212d4a59b2badc0252eb55e060a6869e93bb056c33e46c38d861aec35b8441003e005c35f843f0a765e04bc289dd0a8e150c4f0873309a25b7430882f501615e1e2a389ceaf0b0be451c49dd8a8e2772bc0d7810a7e151c17c89e6af07082c7c257818a7e2b62bbfc7d709ba03d429f9130aefb1904522577b901617f40ca837caa671f543049532aeb719c4bad4493888211142ff866f09255de68e0815f0b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8427084e30a06142428586390c6618dc2738577265a0a3c912830d00aa1bac1008705157a16f4a468fc32ade0c0c36291a90dde1c3c03d907b15be3a3c7288e911cb63a5474b8e831d261b1c01b87a300112b7e56f824f20ca3d6c294904c95bf405c80785291e9d2af681d8f0d1d1240fc12b8117049e128c810900d26be4d5c03c807d059607d47aa813516cd1c16005938b0b1a1f8427085030a12142c31b84e70aee4cb41479225061a1bac1008ae5101e40ec78690411d124114823956f005e045c36787a30d8a1bbc382870b20864034004c73d03fe00243de4a8b844e1f84281863700aa4e2c91286eb157a2b7c5458ae51d12092c81082770dd22272572c00b0fc2138491286eb04021c2436287c308e52b7e3258ad500ea01bc81d903f15af3d543c991c495ab501405b4abd8016089c271863704021c6c1268a8b150e02dc015830302fa06fc9df9020951757dc37494a8950f01d481080bb295129e6095959694eb01d495340db8d92036c96c4a39827a06f42df962700fe47fc20c896d14720e848da4a6f80a24cc2530c25b2919296613893dc94a3011c7bc4a4ba71a05d251fca3f1d1212047434a3f8936123c8164a398b1e06f49814a338b1e46ca516c03300ba026a513c9132c5d288609e81b9008a248a4bfc6f112fe462250ac6c713d1280e36689e89403244c4fac38528a10b6616c82db016909b6039826d24f51fa692087e9216527be02f94cc93db1b3411749e98576019473f49d3825e49424ccd68112151a160e5852d84f6470a216c5470859148e8458ff881b3082c14d40d58016035406c44459f923a140d08f8888872f3c0af4441ae6e30e20c9d6c5032510fe0098998869f1e5c41941939bd237b42ec8c0681cb35e42f18bde803f25f44898c1d2b92309a005c01f14b2064c0054017a7c244843eb400d873e4d1a005c00d003e296471b800b001a18440728971003e2964222834f10a2005c5008a7881cb11040058445003e29641a789b922121f7489185230d0a05acb038851001a184468480e520c1003651f8017142a00344be8913088a007c52c834f10a210fc537400d8016003430485ff0ba6007c52c8445069e214400b8a0114ea185431e8af70a76110a21fc2f1003e29642a1843f0a47005c50a443f803e2964222834f10a200342e9861512e2002c30485ff088a0d3c2009123002e007c52c8a0103d6076442889b9150e20a4a37852d13d227b431f9454869f002c1a7800d0c1210fa1a7c01f14b2111400b8a8b07fe28040058af3069e5d2c9bd976f13de14ec4e9443f803e2964581863f28da2bf400b8a01001600342f085490bfe19f4582843f12e1005e00b96f50015124e2a38e2081cb292c2ea8a50802f005c222801f14b203940058493003e296479e8523088a29d44b889b914c2100476587dd1466289ca3c8181075a4d1c07e8a2d2f0e279e1f48e20887f1594220843f089211a4722978c907f11a4722452b81fa51e21a7c6110015009632e88290aca18fc33d89711372254c420883f0b5e0f342954017802e002a00fd08d0015005e0c9913c8017005c0058a0314b1002e79d800b003e00947b889e70d0e0d3a4f3c6490016279c220801f22a638cc71c91650a5e384a1a7c10515a9005e00b8a591e76390c1a7801714b23cec30589f4869f005c52c800b069d27d600b8a59001615142a08aeb27fe598a00bca210ba627d42f18017149528865108445888a28e2510ce470802195c55e8a2107d658bc8bc8911129e185429d8f68957b100432b95c3157a45e41f48a2c957b148c2ccc3f70ed2265a014c9b927c1005e01480170b32595c3ed815e94f35cfc3404a7787d20e4c2144a078eee4fea361c66f14fd002e3618a590016280e0c98445147203964288a608017002c07246c381ca003432494170d0e1b0c40a87991061039622289e70052007c0728a591e76182c2fc86030ba62b5c5038af115de15947b88a79032a0ffc0b788a11fa61f747ec883d15e62786334884681cb1114220843f032603945728ad71406157439984d513c21ddc80e8abc93c3279c220843f208640d4828906513c24bcc78b4a038aba41742228a771406279c2208029003e065456f816f2b15039651f8e472ee6039253ac67f0ba6515a072c40110a2279c072855d0e661da43cf40e59c6e005c01280e5087e15743998a752a264fec81c905720d23c7437c86cb123d407607e8ad49c6f148c684c6052e71002eba3800a948b149482a4a1b84a248b20e1c1c32c1d283633888b8939f406c83882bb1ec1111617784448d63195c885444585f2273c5109705148a03345068a590326298432b86b113ea5df4222853b283e0bd45258a1b0bc65204547c88f0cf929a6206951893ab0234a8d46bf9dc2091c12a90ba8d774074803414382860f9235bc73310491ac6a8182f90d6e1aec35f86b105ce342417a801f0052005c01292b7088a1e743cd964f04420fc4a0f9437277a059c71b92fb21be27545478a6901da557286fc6b70d761afc3588d0913ce110421f90c3218e14bc37d8f531eb255747ad92911e91431e78b9001052a41aa861cf0d1fee0a548204f3d8cae194c58243d383b220a420683d29c6f0ee4014801f2a06596cb0c4aad882a2122513ca6127c2289a4f0c12513ce38dc9064445ae0a283452c90c72186) (ReplayFast.packedGroup 6 0x8041bb9201083659ec5118a5d01d60a0c7a6830f07a528161648a170402080c1c18281040e541c0828295140a2aa63cc8e9094131f340b34a05822e1e643ce904e93fb0074b4f4105821e007410080231d0204440828f4c85933f744fe810f059228241d68a049413090c1018015003a081c1008ff4859327f416480cd0192080c1008a05073e282455481171d261e743cd8d1120c60a547fe4e9384060804555caab201d2826121810f002a007405a8a41021e0074100855314521d9c327820b0a3a3fe48c99092940b043c1218015003a02c4066820304022aa408b8091011a281450485530e66557a554c203040258d474087992e4127f60878ff714ce0b241d2c3a513fa023410182010486005400e80b12c6a1e4c74c91bd10223a4c55b883d1d2d0e961cf83a5154e2aa41ff83e92c893fde121810f0406005400e820704023fb47fad7252a0e02c27f6d47d075a090c08786b90406005400e8201016227f404696350f3a1e4c8bf8e8b1d2614947444fdd8486043c1018015003a081c10083832bf202c4a838243021e005400e8201040657e405a80c900463f74121810f002a007410082032bf202d4011824504a6404c266900f022604147a74fdd9fe209347fe84cd1ff2041484942c9848603240878203002a0074100802305925c9405a84cd020a421246ac2ff11a93f4e3f887eb0f4659727e5c7571f9621343148633106e0f643a44fcb87aa0f7c41b8fc58c5a1d227d5c3910849213e3c1884e8fb71f6c9a04f79846246d275dc0cd18b939de75d8e771fba06b47c04ebb9d7639940d38faa9d77068c0d08eb6968314fc5a04433ae9a3aea151c4130cd657fc350923f03ba0fc4a2584330546050a7b8d4c703d13da6a9987e12b99155e33585569e7b0ffcabe958c9e77196c2a284690a6d3b2e14587589d5b550c2a395bc9d1f153c30a4e8382de177414f4e7f883a03f40f94e478a7e23e208dc4dd0a82222c49a8867023613ec2998085088e119c26b4e458c7e056eb19815b0859390e44781209c73177433f416982d2212a71bc0f7001520063298a868ffb20043fe85089c6757a400991cc9c27214453b4b6790a22d9a2c3c5d50aca19f494385869bdb11a42d84d098cd21daa2cbc59b295a165a23ac77708e900a60148908980f19b44234bcf87fe58b40f44b678802544a5a8c16f2b812c4e24b87e8961b0da4aa34b058066091c02f94d124c51ebe38387af0a11283e29f8a0e960720d4314862f1096457c3e449b58dea1b2c241871c88a71b2c53a8ff4807700ec22949b1849a1b1c4d889b5045e3f14802834700e204f4a7788bb0b8a3fda57ec0c10096002a57bc49b27052bce037812524dd1cfe1fb94b9290620dc3af850882d31c3441b873f02d12bc63fa921e95df00f439092b3130e053498e4aeb8db215f4a6d4ae580f6464256fc73f0e1e142256bc05b005e5cba56ad0551ec2045474b4abda40e3fe223dd3d92cba0f5c1ea847b10921dfc3d14a8b8fea46fa543c63f0cfd2a0e2b286530b61155e32385570d2126b69e986032471265632c907d0cf901ae03585ad1359227638882cf06c208ea41cc6e71071002e005912a9107002cacf4881801655920c4c00b031105fe005817e8f0b002c3c2487b801655ca42ac00b25f90f8600583e08fb3002ca7e47c98016496a3adc00b0eb51f1e005952e8f8b002ca7647bd801654a20c5c00b0315055600581548f47002c3ec470580165222362c00b0f8d034e00580d28d1b002c5414639801647922dec00b0f8905a600581688a13002c362402b801600aa238c4971d590cc637b805f0d9a0944019833124c611c404d838926924e8a238c6cd13190cc637b86cd04a24772156c2ad21d10c0e8c386b509c9055e02f93ad13dd04de33687f3108d00263f084e30a06142428584e7265a0a3c9c59225026e16342c78009247a0c0c8d4805900e601d4037900d20763c3482090451f1a3f2c7aa81ff0d9e00dc09c80bf0226034443d888310aa26543528750801304dc00487e10a06142c996870502ae0cc481d8f0d1d1240fc08b84a326e50cc6005938b0b1a1f8427084e30a06142c3198637244a1bac10085bd1f8655bc18186c5235211c403d81f5026a41ec5868b4b166a2d440b78fcd1ce6128c7e841579fda04de31b87e12716489409b815722860574198889c82af1bac0ab8ae5207a04dc74486390fc2142c78685032076045c2508bd316262a2c09a91bb201918e60d781b31f1a47dc8104157826e1f8427185030a1618e4319805527164cb491286eb0f4647dc0ae815723521a3481e8e8929f62af4b6a90208d1b18cc9c587e10a061a342858639291a01ecafb813520f62c345a58b530bce4afc82547a3a7161f8431b92250faa227209bc00b0fc2138427185030a12142c31b938b0aee489418680550dd608043d187bd016e00ac84b819f026e0c0c0be889d277e1f24786904129f640fc7c686c5006e1bbc95592ee8f7b01cc0388a8700ea40347e5904129f626c481f47a38fc218dc9c5864b00aa489456a94f30a0640ec0378ad680131f8427185030a12142c273938b0aee4cb41479225061a16342c78009247a0c0c8d4805900e601d4037900d20763c3482090451f1a3f2c7aa81ff0d9e00dc09c80bf0226034443d888110aa269435387bc8013002c9c5858f0b1a)) (q (ReplayFast.packedGroup 6 0x5400e802707aa4f6441b816727e61a4c11581d0841b08341c18649002a4f6ca01869315a20e94b2e87cd2e224d3c41343a58c921a3c33586930ca20e945678acd0aca29c420681d910520054013816703a205ac0f488ad2a16155456543a5802a007401389ff032a059490a420d803a009c10689ff066e29c49f98acf032a05bc1b9954915990dce3248015004e1f340af89ac86771f3489343378c925c72106c649041a5c74538420d8c921ae400e80270d82078c9ed9403159e083456883ad158a201c0ce87e302e63f5a115c19d06e61e5c412420d8c921ae400e93db159e45fc810846924222b22082c85d2985027e10182011d360a0450b40878cda48ea032d025205619e48114001821e080c00a801d040e08040118347020a021c10680650f66027c19b833b06ee08ac1a080dd03723c1478380b308fa1b5c12187371e261a5c117898700024c72115c203041a081c19d8337013e021403287b3010e04140878015003a2a9c1d2950701660f4c1158ab905060464442888711a6232c39b82f5158e42041fe874b05861dccad784cb0f3d0f4e07782e315710e96101820706ee05ac1bc8a7101da4eeca6581e715a2197c4018ace86770cdc04f808500ca1ecc10681050402106c20c84172dc62b4453883a515724eecaa9433780ca0834082810f002a080401180dd1e0a0c64784422b85c6021a070c0ef01da29aa04fc20d010e022610082030111019610680870406080403280898e6a0a02032c065020a021c1068855066e043c1ea82430d72080c00a801d004602cc04f808906fa07449348809258a11e4115894301c108ae7838f091e223c347818f131e161264923408980ca043c00a801d0166067c1a38105010e083419b8419082e0f5412186b9040e08040dc8187067611e411583d31e123bc47868f05062e0222115c10f2cf6080c10090091fe23d3c5018f86813f080c00a880b239a0df2032c087041a215419b8419040600740138a05015e5dec0878337082e08340438347020a106439c8a05015e59ec1218203002a0804011806520123fc4783901120263d3c4fd80e11f0e154c229900f095e149c8064065821e0cdc20b820d010e0d1c20c8739140a11f4b3d8243013e130425780651eb64134293903e80cb1bdc34b89852276483c93180651ea9027e1a38105010e083419b8419082e043c39c9211140a02bc23e967b04860054011809f0dee1a5c4c2913b24c601947758f5301c2139c8b5409f802a009c1008347204e41647fe8f5b206626040328923117a027c115906701d61fec4fb8a8888a711f4504806508a613443cd89ed136128261018015004e08047f890132016248c97444538d72080437b926322762614390931108a5281610182012bd527b603289ec9363080c1008ff31fe23ff47a68fff00ca26c2501c31707490cde42a820d010e04140878203002a08141038023068e0de41bb80dd1c120f9478482011e0a090c00a880b10123c44b5d8f1313f63bc419b81b9242527ee18b91af036246c24c0d02720b23ff481993371f2521560118015021e041406e8f18874b29c40758ab8841b0eac043c10f020a021c1068383151a3fb41d28a66841b08345464087820a081410389fb130238240438a97081e0fc41f24087820a021c4c08f091c1227ec08786b90d661b04103842305f6105c42a83f504023c1400a802715260c6418b8f1914123bc24fdc087020a043c106c01500460374058c20304023c1478382451e11021e082810f0406005410089811e0a3c1c0438249048e3c4c728931b0f3a1e4cb3b40878742080c08289811e0e0804782810f002a00741a38a93041a0eb405889fb1ca2023c0438a9b045e1ccc7894981821e0f4e00a802301b90b261ff8dd4820b0f4c08282c9021e00740118107144626040778f5087a70b241e949818756285a1e9c2e3142d0c467a682951eb904160828a1c822702bcaf5410587060b240648203002a009c1038201019a0414089837906ee0c441e98981052a29042a98ff90a36045c22a8e8102c213144f892dd1f0926060648015004e29042a9904f0a36045c22a8e9102c213144f88f950362416a1e9c2010192043c00a801d0166260486183d3052a3a4408b904f0f3a280a1e9c2011d02045c7fc879d2d760f4c7fe4a03ad76418c1e9c49115350c4606687671481044e164810f0622044c0888a170406005400e820107a63fc47408ff904fe02cc3cd87951ffa11f47ff8a1520010f4e14a8203002a007410083d301662aa414043d3840611f439b83d3202a418c82786cd13d21e5483543d38f361e3c807904d14064142188c419082e59ec2078203002a00741008f4d1e9e0a547ae82fb07a61e6c3c796bb1eb63d5c7af80b3261614947a984af1ea9041606683830406290418881052c0627f61ea8942820b0b2450b8203040e541c087820107ea0cec19e81b90502041414a8aa902220f4c404837887a7105cb3d87991eb90c461c18203040e541c508810f040228a450283d302d606e40c38a4d0cbe3a4c1bc87dd062227f43fa8a5c93fb28440ec8203040a20a420681e9114a22ac4e188450ee65a0451189fd05ad0c46188830f1f093a4e1e9816b07da28440ec810f07f2106c20b81e914ba59ec51188a5105203ac141885d06223d221e9c3ed14220e0c0878203040e) (q (ReplayFast.packedGroup 6 0x3a5612b8e96931f1c9c8389029131e2c3625c84cb148a411a4c7c253200a53dc836847d0e4e41c4132885f09825cb4996948f20aa3c6c147898709ea263c566485fa0be090c38d847d206e3a5482384d10dea04cc752901b0e4e41c442f902904a64014a7b906d291e261c4c2917323a224549028f9b15763f5a42fc72720e21bd442f80451f36245448b91d1240a14bc7eb8f61059a2c3242fd31f264e067c0e28fd710be15f47cd4ea58dea090c124824d200a40a402394f701764c9c83690751fae15ec902885f124a06948b98f9b212a0cbc78d82a726493a5623e84b520aa3a5480d86f704920934802902929ee02ec8368f3920e93a56393871720e24aa4749c5291ec13a4612990049d0304a4731ce631cdb1bd48d59291130a3e6c8e88abb240a3f5a731c6cb04f609c41329029200a406c0349337238e3f5c7cd8a21130d38de3f48a1b1e36385e57e8f9a9c1301dc03d956a9bab06bc0d48f9b15fa3f5a2b5c64d0f9a59743b08757106a20741eb87290ad61422688c5550d251a1e31d85b90d0e184a5e6c0350936489a18dc31b035a2f32009c013001e06625e7c04726a92b8627a86d3042255447524a878efe46f223dcfd30f9a11ea535c3e9150d01a60348a6a8c6b192c31a4a838baa2a0a3edc5f50fb52b46247974c959f095c88c4acd8d8e4982565c4952c092b261c4966a958f1bc48c44ac58cb246323d7c2070f5d0cee326833a95770114a1f484f883e213a136c4cf04d929461d0951e87c30fd4b89426984d25cd21efc3df07c11b7e36f8a50957312d494e4ab788063cba554c4072bc12a9eaff915895272444a114a8980be4eb22dbc65b0b6d0d7e201835e87830f04a7c47c7882e1f1a543c3fb22a929ae12694e8949b19748f945ab83b216aa523c3e92b6129061e09642947f196cac94a3b819a51aa517c40b225d28a612893b094471824a024a1d880a577250bc3ad2ce105a61f8841502d128464b89123275505a60b488b893c70ffcb1749ad87d656a236bc41528b11a669ac837c8863493471b92e6874b57349969532860b58e433f42b3a52a25c2102c77720e5022600a8027011103861ff967d282902260b3808881bf0e1417f96908163456c80d400181be0b7400083a501c100063b3864f01be02c4171875510621ecc51a80df05ba285c0008a2f135a0fec50e8a2904164552070c2e30402043c00a802301ba3c141018f07003a285c12382491ca24ab478940df821e0c1406f80ef1445037e06f80e1021e00740118205074a041c775420581be043c35e86b9003a08040118767020e3d749738f4d1dd60a543c48ab72c162a92070c10f040259ec10282430566037c21883a509ce1d9c0708f4d1eba0c4410895510d3110c60878205056659ec0708eea8567005401182eb01b908160878305021e02c417d80df840a08041fb8769056502c6106810f002a0814103802307e21b5cb8282e72cf60bbc06f83a505ea382477583e513c610c40588aa1152228445314a158a8e584a508c54d1405282620088512dd128167888f0b09323c4a106c8b104191b5e0ee86d694072174075888c93ff080c10090172002092483249f7875a58a24f1cac114f603ac4f1439d873a3de24f8c669289d27b62ea917893b705ac2d849b18c9e59a24d6c3e907d62a9a421c657108526062f18a8683db1ddc07a81ec90bb1964ac646358aa6551204fc49526a50226044885d0c6a075c40a809e8c6b08344f88a55013e18d42f188151f211b5e20986d690bb08340448819102e21744f88a550c6a178c7c8485d840608041dd8453142d1b5e1f8915e8113217436b898101120eec4f840898dae02244c0c2030402285cb6882010406114c40d8981200615fc7fd49818406260480c82471d2926061018201063e15fc5498453103640441238e8c90bb18d436bc2030dae285c7c382011f0a091c72d46d784060054100802304861cd417b82eb01ba3e147c38e5b1f323e4c778805f0dae1bdc38f8987234608447ca879b0f1e3e3c9c48f9690ab1e6c3494737840600740138207032a58ac0cc46c1947e5d3a2bac2030402114e68896352026091c7fe43738c8a500a115c7e311a90836106860f13e2083430786030bf2182c115837314761acc00a84630d82009c2ba81650c92114c31ac14d1451114e00e86b908f21af40118f8b1f1a385c23f8f8f0d0e4f2a1e9c65f02de2f3a1b9c20d0c1628ec106860f004e180c3058015003a02cc11586b90bf211e4359846302ca27c41008a29029a0dcc7c684851f150dce7318e611cba120c734881b102a397c18c8e6c845708343018a46841b08ac4f88027002a057c106864906e6291c0a68f910bb2114a1d2ca1d019a2902182c015004603743b8830484571924b8e822b040a081ca01868f0c6a0e941e983ad288a1cdc42a841728220f944ed83f70001215657086bd0d7200740118abb0f1204343bb80f51edd1cde1d283ff041a0fa4324971d04560f4c1d68737003a4f6c35c868f22fe194481290210b4e564239bc64908a74f6c52643d38c924f6c526864927b65c74a0186b90d82201c013801d033a45fcab5903d20be16b47e743a58c925c74508422b870608aca088649040a081c9ed94030d1e18d41f283f7074a00044e543a58d72005400e80270d82067440381d1265e059a115c3830c92) (ReplayFast.packedGroup 6 0x41d4364857f136e4ca41278fd7203601f49af40b5835e53d2031d05f05aa401403190470106419c37a831b0d9a3e6c05a81fd2052491404190670dea01249028fd7267e4c9c26081290fab555482a41fd84a64c8205ac24304f64c848144063a0be0b54802831b0106419c7cd80630486099413d901b264640a2031d05f05aa40147cd808320ce012418d84af00c640a412993210dde29d2031c075016a04bc78d81291ec202fc05b86cd007a07f499f8fd70272018c3ea824912ff228c80d47d5953a0eb4283926b130e4e8c80d431b8092020c8338f9b08fa123424f904720aa01d4a518133157241b405a9071048609ec814897f235d0b5682f808320ce0b54246849f208e296482a42d585aa411c52c84af06350b56a7b906d0dd609c49958f1b05aa0124110828f0106419c37a8988863753dc02486eb04e2088c995938b0fc2192c28e87d52dc90b5627384f50fc2130482a42ab85aa41da062c10703de03120a8c4a9068903c62c6938a812b228c823408382a23d843ce905501063a5ca79875081073e6c0a880830f3a41547b0809501e21d4471e8709103640a412582512036522c80240f181063e6c0a88f610f3a415404a80850a4e411c40d89a70f32205481481cd20ea50dc18d4095822a00c402d824304fa099c814901b055602540788fd7134e1d462939046810705447b080830ea23a5a570cf610ea353cc3a8408382a2020c285c79d1ec24154293850a810705447b080831fae01fc3a84ad784f2264e3c888958a5e41c2041cf9b20be06bc01881511ec2016c042816b039e020c121827d04ce40a480d80f115ae025478d938115a9020e042905f04e64014440901b0106091c2568bd30f3a128482a48819ec202043a8c79d0527411c13cc52720a909ce007808520be3d84aab8f1b022209cc2e6956b162e1e7409a4273aaae50cc23384ad26b61e749c58009237105467cd827900ee01bc03d80791fae3a5c823901b034204e40188317200a054482f8e09091e2b848ed91e682a3003c13982c7061a4cec147943320da130c925938b0fc21e4c83a857709ce41c4367815124c2264444a42798526401402a827920be130c9c587e10b1a41d4273857704e650cc3c9933b058e41b4838828f061a1b3c39e87512e46264a13cce3d052640148d3904726fe406c02a8f9b04f23a5c01881af091e09cca19955726760b1c8368f1b051e0a941508ae110e221bc43e91d123ce55ac3ce9055022e149427a907101a20b4405e810d03de2202570d5571e36017c4ddc097022e226a13cc5d300aa09e426380b70dbe4e2c1db87d510410a4e14991bb2035230e40b90288527076c74b82471186411c25693a526ca41c482a8293024e3c6c5708514918717d444dc79d20a91de67af90288beb076c74b82470526122c087812713de149478d887120e2468c3c5821120d90c5e0ed8e97048e00cc36e800f00ee01ec7eb9047297e417c26191df2496118c7cd90750aee068409c93148527055c83381db1d2e091c149827d20520c5c23e848b0942411c82f89bb274a477c2df85a320e23e6c44d8fd6862f055c83381db1d2e0a4c13e90290556091c019805f013621c443791a326ea41d418b8f9b258a12b4823925d018217d218bc15720ce0a4c13e902903b63a5c019805f048e0aac04d887123460c5c10986d30a2b1e64836450ba34e411a155c1b3035a417c8ef8f9a8527055c83381db1d2e091c02f82930a1612b482382ab0b46479c49588c310f24ebc85982b50e023c6a155c15720ce076c74b82470066142c25690470986417ca5f8fd7052614547cd813d00be38f43bc886f2166026c78d819f1baa0aac8ff81990832457a3bcc15720ce076c74b82470066142c25690470986417ca5f8fd70526497496f80c1033e17d62928f1b20e2526478c451582ae419c0ed8e97048e00cc82f94bf1fae017c0a49283035e21c443793b92346168c2b992df20ea205c0eb450b82ae419c0ed8e97048e0a4c019805f0dba38f45a58a9b022e3c6c02780c10a2a118c230802b0a1615b431d87791376411c92e886f115e026c6ea905f23be16347cd857320e90a4e23e848b0942411c82f93a51376269c8ef881b20e2168c7eb8f9b113640a20edc06f02525cc20abc1571e36013c09381db1d2e01bc149847d093e02d482f827b246a47345798fdd20510a4e0378127009e092437b86cd0e42261c4c291a322764d4482384af016a02cc13d9029235e4d2c7cc41db82ae3c6c09380c103b641b412486cd01d238ec71f803309465324a098987130a0ad48d1913b0b86084c149829127521494823807b23f1055e0748e3b1c7e17d474b805f0946045c9c481568beb092437b86cd00de04a402485f5208e12247f684c520be34fc4bd90290a2e4c847eb8f9b027a22ea69fd05f0492411c244853b015e3a7481481bf0b9a55ac83c86930cf234fa7f6c049016a02cc13d90291d3a417c91a91cd24de3f7683a8fd7117e3e6a74ec2490dee145c9908f988beb0124094806f04921bdc36694bd095e41c405a80b315c209ec8369029281617d482f849f26423a747cccf9b03723f5a2fac4af0bea2b927bcc81b20513dbe24d8f5f9036417a797c81520e93c663c5906c82571494297905502563d82510d14b266e41d440a905e80db1c0c0368a21117a2494931931323cd)))) (q (q (ReplayFast.packedGroup 6 0x100c14181a925ed030e02c827b1d2e017c37b8083006200240298e3d0392163c42b940b20da030c07885110a0614340a0813d1e361a1c7eb82112932411c96a88ae810701640048e3d04f63a5c25284910946417c82390550392163c07888570282140c286868680b3016480d80831d2e002402981770256163c42b876d08c504ae018800900a6417c0958fd722e206ec9ce807d06d21aac8d684630cde16247de4177833e53d41d6926b208d01660418e97006600c400492c520ea1b2402f8059033e072482f84a5245e4e8a02cc009258a1c6c40e805901063a5c00480531c7a163c42b84630d5605dc24884a3208e41542dd847882ef0024029858f281641b442b80831d2e017c37b80311c7a2f4c06180f10a22140c28681411e361a1c1089047115e4b5409e8fd681873a5c02f86f7006600c400492c520ea1b2482a815713f501660418e9700620024029801b00b2411c03f8fd70256030c82f412b894a06a45e940f180a6030e2c7816080b3006c02f86f7006600c400492c520ea1b242488bd300b241540618f6100ee3f5c0d492d520be22bc9d08a32818714bc3ca9070810700244d781c500de07ba018c009048600c48148055200a09541248e9704d2406a02ac6eb23ed00c6121800900a6095c129824d1d2e401480d8bcf0dd64e2c0ae82228013020c8338031001240a40bb80550486095c129824d1d2e401480d8049246a2f3c375938b0442088c03982a505b24fbcaa340558186411c0bb80551fae03c400490290106419c7cd82d520ea55b445f8e972036012439392c7025641c216ac1770186411c00490290062020c8338f9b246a163474b938b092249e4a69900482ef030c8238009205200c404190671f3611f426282d51d2d015600490290106419c07881771d220152078c0310106419c36686c9200a03c483a40558186411c00490290062020c8338f9b02ee40148d788b710ee015483a92351d2e124493c4055801240a404190671f3605dc80291af2346261c061904700aa00c4ab692d91d2e122402491cd08bf04cc82a41778186411c00490290062020c8338f9b2ada3a5c138923c8187002481480310106419c7cd8e3d0956030c8028a612716406c2c69075117e05467e18fd68187015400490290106419c7cd86cd235e094c98b4055801240a4018808320ce3e6c71e86f50dee1bc4823901b20e212ac530896d228e1c9c16790051fae168c74b917b235e01740d08139068e05da004c08320ce002401ec6f51312411a004ce3d0012406c131803d200a0154375935d14c24d7c110904700f20a847b08063913a225201ec0092036098c01880631d2e020c83382550079018e02484c503964d5201ec031007a206483a403d8012406c13180310106419c7cd8573115e226401e80631d2e0124374406388fa098c2489047250a49ac8a3925f1fad00f67cd85732346261c041931120cd002604190671f3607fc00490050492018c01e8e9700be030c008800f009e3c6c0a890750ae622bc45b913b10ee08b44f78695056a043c0838f6082a3206401840c383fe0024802808320ce0924031803d1d2e017c0188e3b1c7e030c78d815120ea1b9c2c68463095612f482390550a4a149c54490b282a3020c83382490d9a05447cd40c38012401404190670492018c3668f9b018641d40a8d1a50ae5030e041906700621b9c2c6846508c614442559055208e01660ab9554807b3e6c01e80310092131491a827b2542072c91e80b713a62a7483a8f611fae016478d8573017e474a031c009200a00c4041906700c63a5c024827b0dd1018e23e808320ce0924113803100be1244251904720aa018c008800f009e527478d80c3115e44ec11682b526c6273a061c0311f3615cc1089075296241b2031c0311c7a53848368063051e0a5478d899d0a2204c4355845f2ca2030c2c585b908f1018ea70906d0106419c1248f9b007a089c2e188af116644ec4c8822d0f2a41c44e78acd02a2139c3558460801300c404190671f3638f402a86eb04de4cac1108f1b051e00dc031847d27161f842c584e70dd23a5c1278491208e00242dc8ae51ec23f0c08880bf1fae4e5443980d08dd311f40e580b723860c6e03a90550912411a031c05504de00c4041906700c6093c74b84c52542072c05b81efa3863d8405ac0750525018e02a86eb04de088471e822326ae4cac78d86e920ea00c404190671f36018c74b84c505e24942031c6c900be00dc391822f130a262c1a3913b10ee08b404d80990d2a0ad40cf81a1021e3d847eb81ef020500c604190671f3638f482f80631d2e129405a9047063640a44c48031200a01543748a6120ea406c364824f250100c60419067016a411c18d90291312417c0318e97094a3e6c366825500624a0480d40318106419c0318e9704aa1b3405a9047063640a44c48f9b20be06bc2528031250a098c7eb81cf17a64d6402e84a9059a27ee56a938693131bdc378901b20e20204290c26324650c6e05a90470106419c82f80631d2e12947cd825706364014198932113f6406c378834720e20b3c8bd431b8106419c82f80631d2e095c05a9047094a3e6c71e8a6120364b8c29040b59f36417c0318e970106419c25280b520520b5612b92e324f102d604190670dea3e6c82f80631d2e06bc25280311c7a02d480280550dd2) (ReplayFast.packedGroup 6 0x2b82004c031005e411c01c9005001224a44c586cd08fa1bd438e400980aa006c74b803109824154262905f08fa00bc82386f5001248142938fd71ec204a455d40558072401400d8e970062130482a802f208e149c7b0815704ca406a01cc03100363a5c004803920ea165419c939b015e058a01cc03108fa00bc82386f500363a5c262905f00723f5c902892913164a4a01cc01b1d2e00c42609055005e411c71e80710072406c12f914d0e2241da01cc01b1d2e00c4004813d037200e483a86c900e211f401790471176090c1268055205100e62ca919a805f006c74b94f3095e00c4833401b8072419c00d8fd7005e411c03f91a6805f002401c906700d2401413b90291c7a014c00d8fd726c2406c125813d23be417c0d98201091e02747b0807715fa002c78d80bd018e00bc97893b910e221bc2d1887d2276483c1a3819d03e2164c9c59397097e139c82a8117019d027601c8ad720cd006e004803920ce477c82f8069200a09dc81481b3010a38f40b581d50036411c4d9901b14de098403c82728037002401c906723be01a48028277010a05ac0ea905f205206cc36e8053095a469c9bc92c508c6006c80d90750aee092c107830d02bd01a601c906700d2411c25693792036027418b919c813b3d8401c90671136002401c906700d2411c9bc901b048e00cc8ef905f09424d9c3c9907080d300e48338069048e0272034c03920ce01a404ed01b23762b5c7b04083a3765552034c0090072419c8ef905f091e01a401986dd00a638f4a5f87031fae020c82a9381097e4d3c2818f1b08c641b42c986d304220a54a4c88af160a47840cf913b068e043c08893af1ec20ad40f88102810700cc004803920ce477c041905e80d300cc004803920ce477c82f86dd00a64d6c2309047097e4154034901b048e020ea5f8fd70a4e3d8403b85f480d300e483391bb1102142a01cc009006211f4034901b0072411c37a808325f241d404e84bd20be030c802825529ea25e40d981a9130a40a47eb91d100fa0da4a5a91ac818700240418031013a12f482f8069203600e482386f508fa1bac06180db272e01f4814857703563f5a04ec12b20a9020e034901b0072411c041809d20a904ae034901b0072411c04ec5271ec201e40614083806211f400484bd0a22143c82f8f1b20da020c80282552932067c0d481411fad020e01884bd08ae1154034901b010a002402980c301b6006c03e81d502c101a6018812b08ae01a40048083013a4012041c08310ee262c12786f7006211f4988412b810621dc4c5824f006211f400492f9215e41d2041c05f049e00c423e80850012020c80286cd006627bc04d819f025612f4254905f208e06a47eb813d02824be483a8979130a22ec89d80772c024c320a0c05308aa46da095d05502ae2b52041c0690106002204ec26f23ed01a6127803108fa00248148331200a08040a0812b1e360a9ca4290750d9201a47eb8afd013a144409880e2813b3d8423e808520aa2b54293809d208e06cc255905e82831bdc018847d001221bc43b913b13161d0c96c8fd720ea04f4865412b805e017c23e90b3293e04aa01cc081007104ae82a84bd20bd036e12e91f6818700240298e3d0186095c12a902926be4012061c039208e00c406d9071059e48cc290825b20524014061905f097a41542938f612576043c08b91f91e35036e01c90470dea00c423e800900a638f406d905f018640a4131935f200a04ac7eb81a9240a476c516412b84060024029813d03760da411c887b01e314bc7b040db806212f452240c3801206cca7a90050dd6096c99594df1e3641b401790d88073080c018847d001238f425584a920be415401c90710de22984802825500664c444c588772e523d84166935904c640a40d9972725e23f5c02ccafd1e3500e601c8243246500e601c8521205100e601884ab20be11f40048e3d03662984167900522f61b340198347276641d43c7906d29321a5c78d89871316468c43b82132e4e0c347eb813d273d00c60048053258a41d4364803100b2030c01c8e9701e2401401993752346261c06d940b20da2b1c838812b2416411c04089608257129424884a320be411c88d905481b703c4802805900124b1483a803100723a5c01993752346261c45a89a5063215dc2c780db094a417a078c009258a01641c1871b2716163c411403981860024029807300724014375938b04be088c0ae80b6807303c482f80c300b200c400492c520ea04ac00492c520ea4dd401c80431e3504ae8d1898712f20252078c0c325320022061c009258a41d402c86c9203604ac2c7938b200a03c403483311fae3a5c0dc80c281e30024095858f2716401480d805900624b1483a80f11d2e1244019904726ea28e44578fd722761d0a078d01b001204ac2c7938b200a014ca05906d00b200c40e380c31fae1d0c45e91a3042203c478d812f017103c6004812b038e163c9c5900500a6502c836885700b200c49629075042203c478d80b30a220c6a095c05907061c6c00492c5104503c6138812f200a3c6c01c937480b300248148059200a020e137805480b340a402c808304c6406a061c053236d020e814808300b200c400492c520ea1b2471d8e3f0dee09ec74b803300be030c82f93a3045e261c4c2898b234644ec43b85c3042608b404d8313063a)) (q (ReplayFast.packedGroup 6 0x3a5c03a89a724f620547eb8f9b20ea068c09c85812629002e0049037001640a47b7879320e21e64836873d001240dc368800520361bf400d800b2052017c01a81ff086e38ec71f803904ee4014123805520ea15ec8c18bcd22de245c49081a9227644d4431822d24c61e9410982b92d0223b446a40558016230a01cc0052036006c00490370f3241b43688f9b02ea017c5258247200a248443c95571e36001480d805f001240dc01a801b035e26ea00dc7790017001480d805f001240dc01a8e3b1c7e092c01c90050036002c45e88c122e621dc494949f0136417c0cf81ad034e3e6c7eb813d134e1644823907523ce1b5432d845124aa137432185791501006e0049037092e226a005c0052036092c02f8009206e00d400589171242474443c949f0136026482f819f034e043c02c8fd7134e411c8f385a325bd002e01c9005001240dc01a800b208e006c7eb89a700fe417c8cf918320aa41d402a86d120da3ac419c8f9b255e555c2798f1a80ab002481b8451105613c42798f9b20da0ac478d401b80724014002901b0496002481b934b0dfa41c43c5906d212a555c78d400b80724014002901b0496017c0049037006a38f44b493af241e3f5c15a8347001624ac43c949f0036026c04c905f1f36067c0878051027a164483a86d524aa15dc0b2832b066a015402cc0052036092c02f87930105015603b80c50205002e002901b0496483c1a493af12d200e480291e70a2a196c02f8009206e00d40ff8e3b1c7e1b442d084510aca190c26e800b12c621c4432949f0b65002e26e865b1fae08040049037086e38ec71f85650896190c4b188650b6620ac7cd809500a2141c05e80f300163d8201cc0052036092c02f8009206e00d471d8e3f0db200e450d8f9b00aa21c44379173234644ec8e8937729e2473c10993750c860c3c18a805920aa025c9b29047275e483c8f382830696159432d84dd12d5025e1478009206e4ddc27394f123a244ec002901b0db207fc21b8e3b1c7e3d84041878d20da4254148874d1e3604c4b28919f208e1c0c9d791e7226a0adc2b289050f4d02562b3813b2a15020e80d9071139e4db202cc009206e4ddc27380052036017c01a87e908e23c6c836804b0f160ab483893671ec10156002901b00be002481b803914363e6c1258383006a0214a4f97270136026482f8fd7033e04f44d390470f3a415456a8e37002a1cdc49185a3124a479a01cc0052036092c0049037006a121424d904720be269c7eb8815034e0d349d99074800b099c002401b890a49e2002c79d00363e6c004903700723a5c82a849700b200148148a29200a015401f91bb2aae3d8478d805b017e13cc04b887110fa033a02cd1bb15a9001601c8e97000a3f5c02e8009206e125c02a801b1f3600fc04b887122e633f404e405580723a5c00d8f9b035a068481480051fad00e68dd8f6100e600e49369046807314bc017c72720e1006e3858203001238f400d85a300b200bc74b826d00e6579c02292c120be525420b956b027a06e455d938f06de00ac3469129051218c431483e5088649c48db402f80b2415400490371c7a021401a849700723f5c02e802f200a09dc537939b205201e483a81a715aa1b5404b887122e6114427884f320da529478d402f80723f5c02c9055005e020c814402f801240dc24b972710e245cc238906d0f1641c4294802e8073006c2d1870b00fa00e48bf9046807338f403e8a6f200a0014814870b2b02015409e8009206e016482a8497006a0214101846700c22c4c71b8f1b1ec22b5402580390132134c43881bd1245016600d8059099212cc82f90472ad601f48dd925300d322547b04059812a3a5c00d85a3001240dc71e9147208e121402c905f102a41d40348fd701864014537807913263d82061c009206e00d47bc972704a20e62034c70b00b2417c40a9075012a3a5c00490370036168c8a39047090a1e5c71e800500fa56048148a6f00aa401418c94371a31016604a8e97001240dc00d85a3228e411c242870b0f2e41b41018e3d2ad6001403e9581205229bc0348055036640147b0949900b1025600d85a304da1334960905f08ee55aa00dc01b012a030c74b84cd04d1030e0049037000a3f5c061891d232a206c40b905f20ea126c0d4857b0bd1030e00490371036205c82f918320e9025682a801b012a3a5c13484bb208e0aacaaa409d902e41d204ac01b04ee401482a8083801240dc24b8041000a3f5c40d9079102e417c33c907503524a9201cd055022a002481b84970139006e00490372052006c74b803923763d84041905515aa125c04a8055013b0ba45a54095a6b21d42041d1bb1ec200e4034c993012900e600d8e97205211f401c9047096e12cc9ac905f00aa46ec00490371d2e06cc82a8ad515ee21d48ca90790cf217aa01cc01b1d2e40a43858467007259bca4a958104763d847eb9471034e09e426481d50b9a2fac07a8bc2807346ec01c8f6080ab38f4128900500a24cec16382cb06560a1201cc52f059e41c200dc20300e60114a4a801b08ee04f455d84cd097600ac07c8031a0aa5554823401b80e6525438595e7268e006c26684bb20aa020c823402fa3763d8200dc04500e6525471e933d200a09b482f8009206e4b2c16d809508ce12042e68d351b66082c6b640098012419c00d8e9703b6) (q (ReplayFast.packedGroup 6 0x72c4c184cb1e36247c82a4019801600f41218009206e001483386cb1c7a006491990710de24d7c02693911e3500f600290672052263c74a4019848600148338e3d0032003c03c807301023d8474b904704ae40a49ae803d0542018a01ed35d043a088419486ab0d5a466411d828d06c1002e0049037000a419c3658e3d00163a5c01a80550486095c12782552052406c802801b007a415402c906d0e3a261c8b994e3212a139c78d804d054e04c4b28935e80b31b941549433043e0044007832d065208fc8cc86b5051a0d8411c403d80b2411c002906704ae40a400d8009206e00d4365891f136a3c6c4c3803d22e6257c8364059800a419c12b902900360954802824f2036090c00490370d9638f49b482af123e3c6a02ac05900c2411c02a8009206e002c74b8035000a419c4c3898b22e621dca7184e700d23c6c036905512be5ca48368f61274a41c4378806f801240dc00290670d9600e487b82ad1fd240140258aef1f3501b60058e9700c2411c0029067001240dc01a898722e6538c27380691e3604c44c5887700aa00e47f4806d130a44ec3ca88a3010501b671e807b068a030435c91910ac20c0c6ea8ed320bd01a60029067001240dc4c39173212a4a7c836879b20a9018602a8009206e002c74b8035000a419c36580610dea26dc1ae91ab033e417c4c38985131645cc8e88877220652ac04c85770b46472c309905510321a24034879b20d901a63a5883080ab40a4004903700163a5c00290671c7638fc02c898b00aa411c43b8acf1fae3f0c4124059801240dc00290670d96482c3918043208d01561ae89568087001483386f712fd00f6002906704860954a6a90048073017c02e901b250a3f5a00dc005007a419a005c0550036411c005901b04ca010c78d803920be00148338009206e39b4a5d845e80730014833800b2036006c8238039200a099437a807324f63e6c02c81fd20510166005901b04ca006c034904680ab006c823800520ce090c02a900504a640a402c905f00d3072c95091c30fa90166005901b000a419c02a900504a640a41348f9b0e4e41c400d90470dea002481b8915122e4744902852f1fae3d840df885880ab006c823800b203600e676e80471336015200dc97f001700148338009206e1bdc0059005008e006c121824d205202eca7b907520da00e4823807514b202dc82a81cb1e72417a01cc009206e002c802800520ce006ca7b906d00723c6c84a891723a2090c023824d20524cfc7eb86f7240a417c92892a100ab04cc3ea4039801640140029067003609348148243001240dc01c89d3025e411c752905e8037006c836800b007753dc802401b8016401400290670dee002481b86cb0e42261c8b990951e36006c8238271007304bc83f401b801240dc00290670dee1b2c390898722e6425478d89852276002c80293af26a23d840778271025e2d2a005c00520ce092400d89870015006e00290670492002481b80412346170c147917329c6006c002906704921bdc00490370d961e3c3cd907120aa4c2c4f48f1b24523d8200dc4e7000a419c004903720da257c27b90551e3604cc071400b8012539481b4007838238ca002c00b1d2e00e401d8f9b008a00140e2897b1ec2001c4d791c30169001e0058e9700763e6c0228005038a25ec7b084cd09760a4a002c03b1f36001c802801b00163a5c002901b001240dc814824500b2417c02a84bb208e145c0368fd680ab001c8028005203640a4122803b1f36006c01c800b1d2e11dc02a4059800e4014002901b205209140058e9700763e6c022801b0072133c9158055a6d63f5a01dc0052036001c802801b001240dc01d9029048a288201dc01b000e401400490371036417c575891d134a15f440b9075063e1a6a003c00720be206c0058e97000e417c9a68fd700763e6c09c8009206e00fc00d9029034645d4797403b80163a5c003905f269a3f5c26793b5003600e4002901b04ee071c814837d01720d345fb8d25072e0bb46df400780163a5c01c9319208e1b7c18693b5051e011c00d80052036002481b8055099a415401d827701763e6c83a803f19fa245c48d891d23a221fc4a3889723ce149cab58f61264e04940878f1b09e6034400392730bba154201dc05500b2174c0058e9700724c6482393b50402006c002901b001240dc81480690b4617348f38925124e45cc8ca806f1f364e6c09e8abb20ea034c36a857b00763c6a037c57d1ee501a60058e97099a01a47cd90290362415400490370afa00fc0058e970036555ca7b8a73089e19e483c4069a052001480d800b1d2e00e498c90470e064ed436f83f30036002481b939b20ea15ec0d58fd729de4e3c95c953880b3002c74b84cd20aa4c64823806f2aa901562e980052036002c74b9319208e1c0c36f830d0036002481b805500e23f5cab585cd240a249444992751f3609dc814837d069a373202ac00b1d2e4ed402380391561006e01c800b1d2e002481b847d0036417c24087e7208d00e6005827f1d2d006e23e800b1d2e006c80280470072411c03a87092df202da01cc00b1d2e006c802804708fa002481b847f20aa1e4453c80688037206c814847d00163a5c002901b001240dc10482450036411c23f9055102a470c8f59075068218247cd83191a39006e00490370082001480d82450016) (ReplayFast.packedGroup 6 0x417b82e9002a2a441788a8d2ed2298a025c00105ee0be400a8a9705d22a441fe82f1151a0fac0878203003a0804011804b021a298c0ec866301ea083455080552ed23d347a78e151cae07ac09887750066017c4558f571526150c8f192628097083401fc00105ee0ba400a8a9105f22a5c0738aa3007e081200ac0150002012c094878f0f321e6c030404b802a1e642ba403d8f3600e633586490d2100560258015000200e497381292a6a01b201cc0590072005400082e90d7a1ae41018789007a42f202cc015000204cc3ce806c807b00e400a80010d72080c00e90b10a5214947b690ad0252461c399806c8073005401c800101d2016c09982e90d7a1ae402592e70f12016201cc04b002a0004034879301ce01bc01c800105f2083401e8a3480df04a47ae405b802a01b43c9879d00b601bc1238e590a523b8a037c2011ed614a484f406d84060804036405b840608048588ff9048e3b42025c00105d20074011810d00b601a43cd804a80d30054034406d9d4601b485c82471dbd01b612a82491d5d01a610182012d71016e00082e9003a008c08680150f321e743c98f5d00b3413c294906a80971e3c03040158096080c10084530e96012c35c86b3002a0074b2e94370e660224231918715da016c360404b841a012c000812f025204cc3a582f105d208045528ac300b21e4c86380550a523fe414a8f0e80b3080c100955f2aba14fc2a1852715822afc86184af0a35012e000812f02521d2c17882e90d7a1ae4100804b15660164973878900c62c1a025c001025e04a4099874b05e21ae4100804b0c9e503428d827510620f541fa9235225229d4abc80f514ce29c4861820b25ad012e000812f025204cc17880690f3e4b44036804b141e2aba036c2010a7e150c5578ae7099e431c294957880d3000417486bd0d72080c10087890f264b9caaf955d0a7e03d453d40638eee431a030c2030402557c4ff85292ab9016e10182012da2206c2294059800204bc09482f105d20804a758ab300ab0c44775404d802a007434985fb0bee02da025c20304023fe402582951dda3cfc15d8f288097444485882bb1eed011e3e6963a80870edcae9404187d2038201fcaa110a22a8a01eca5510a2297201dc8191d3d00e61018201217e42841238ee4806b091485d4031a19a42a41249088805f1afc7709083049e4272016c6450ab61804345401b84523d9200cc66b0aaa1a42000c0011395002e1fe80292c5d002699680510b3900160049037000a419c005847d0906125424e904720aa3a5c00c88a314b202c200cc00520ce002481b800b093a3a5c24a90550906411c00c8a592009006600c9029001611f40049037000a419c24a90550906411c021849d1d2e01d424c905f114604cc80d926f1f3646bc457913b2696054200cc00520ce002481b800b093a3a5c24a90550932417c23e868480170014833801925c60014004802d001600c426d84d520aa40dc74b80350032419cb948f6100f6006c02f901b0e2e00ba00dc00500160024016803109aa136c74b801b205240dc8338acf1fae16fc01a801920aa5ca47b0809b2166067c0d68f1b0e6e385a00dc00500160024016803109aa415481b8e97006a0064833801b007200ec4c3898b22e621dca71910d253e0264273906d1e3601bc56a403b800a002400d903700324ac48334031801240dc00c800520ce1b2c01890470dea45a40168e970062411c00c8009206e00d4002906706ba1bd400584d70a761b2c71d8e3f2206538c3218723130a255c26e91d1205252ac2b2865b1202258c4b888650cfa16cc235901b04c6182c6234031801240dc0168e970032002c00290670962417c01886ef0dee1bc44c4901b20e240a41678081036645ec8bf947d276e3d8402d91128063002481b8019000a419c36591dd001612c482f800520ce00640049037005a3a5c01a91d520ea00c47b0812d00f600ec01e8f1b25e2067c0d981a9035e40a47eb8f9b06664a1480d930d056a041c0089212807b00b474b800520ce4e1438092e1203500ee004903700320014a4990668063002c258905f000a419c00c8009206e00b474b803523aa41d43658031220615dc4c6802d1d2e00640029067001240dc02d92371f361a547f48f1b033e06cc0d4804b205249247eb4031803200148338009211e40da017c05d22fe16fc7eb402d8032002481b800520ce1b2c01d906d00624154278802f0e42027ca508987130a00b401f80411e3645cc89d8f9b200a04bc153844d290a09c4992907515760cbc2bd8fd72052417c3a181c7263e406a017c00520ce1bdc378802f203500c600c800b000a419c0048031206d00ee01d878f20e100ee004903729ee401400c800520ce1bc401d905529423c6c9148e9280770064005800520ce002481b84cb096a417c8238e8101e100c62658133096a417c731904680330064836803b00623a5a01dc03b2036090c00290671c7a095c12a902900b24012018c01920da002c0189071000a419c0048b0d10bd00ee002803b20cd00c600290670062406c01dc24f049200ec74b4031848600148338e3d007a0164393900504aa3a5a00cc00b0012001483380192036093c124824d1d2e4014814885f008e072c25c84cb12f600c200cc00b001240dc00290670d9600f400c801b200a095474b885f00e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214421441cb8c7e19740e5867c83d30be44e641cb8c7e10dc21e843912e225cc4a9894b2d5616142c187e3029205343d98a31073628aa098ca5f0166295c31f86530262284c21b843d087254343ee96ab12aa21944a589750b0a19f40a68a2b07ea584429f8a42839312ac3094133887210ec2a380ef0cfa24ec2994131816610f421d81d90cbe05bc098895d10ca22b40f483cf12c618fc52b40b3a7e6293c0998a5f039207f40f780b28393072c90881c90bae28f20f7c50103de3422099c1c90cba20a40e59211026607fc51e85d70402078c0f88555283108069088a3d016610ec5098201247e155c4ac80e9139a219c51f41ff826607fa100c0b30396484421e8439147a284c2eb89db0d4107fe0e4865d105207f405981cb0aee484421b843d0876512c3a590a703fe175c5748e2d26f907fe05994d70f66512c3a5865d039610dc21e84390876160c4a4894d12a6076c49a85b103b213e40b586a114f907f60fe81338396190c09980b283fb07f49088a3c83fb14ec059864924ee07f429e970515f507f629d8649039220a4348866b0ca21a4c2e9941903e3284c4f981d903e107be3b987dd03dd02ce0598a3683b710f421d88290cba24020e5c0b303b62b6c30181db0166072c571837315b5076ea0f81da83e305bc0a841ef887a10e421d865b0a6251d42d740f9887a10e407c41db83964fe458041cb839619ac9e98a488397284c0e5909b1491072e29d840d0282157c4e641c9a7e6293a0e3c8290cba0542070c0e1295e20c20bbc40902c904ee21e8439087605040768663079e04ea0bac4e10095054621e843902a102ce05994110166157c0e4864728c2071c0bb81751425071e00c81c8837705cca0a885b0b6106ce3e0806c82ef174c9fa40b382ee290c05992110c0606ae2aa86470ece1db43488633281a5b4cb5f418b809e44fa059c0b3035634440bb921115d227945058af90366191457a85d7031506ce908817715d203140dd8a7c835702cc0bb8667035654944f28a7d0c921a2c29d81b28357199c908952514165c740c1862b0b9617240d592c88167071c05941c982ee290a0e3c1770cd6549452141b987aa4f62059c177242202cc4ef89e513a2549433381b913d502ce0bb92110166344457440b3833e05dc908808f0a8a06cc53e85552a4a02cc33385df150902ce21b8439016506ee1ff8545028102ce76690ed0166436a0c5c437087240f4818847323221aac007846082ef071c0dd8add037619a4a2781772422062a0e3c1bb0cd2513c0bb9211038e062e9fa818b147a07242a58141142507260c589d113ae14f40b241c7838e06ec0bb92112a1a039c4a293f5149e28f44e684390a9629242eb879521d9071e0bb83730377297c0dd81770d250716322868b0c621f34b2e933924ca166a0ddc177066e14ec2af8a13139a10040a041b98bbe05a20d9c3ff028106ae3898344831b1924347414181da05020c5c3fd07fe29b20c4c0ef286105fe3ee85ae81f303e49cc417782ee05fc4e6801d142505fe30785d3031205fc9ff8a1e831348442a58a3c82ff033490889f3147a023c21b84390246129c496888882ef174c30785f902eb27cc0b48a4e8167012403a80b282d3197c098885b2dd9059607a814082c305c4523415784fa09ec26d41558602577a0a8c0f912aa16c200cc6470031050621c843b0cc6463c0f5413d94860634524406189c6018209dd3c3120504ceb828a42826310f421c816f0b6104ae0468395036d049611883ab082e0b1416b41178caa24244889177129e14d430c867c822b02040fd41118c2a223ca404105880220a414183eb0209036e06d861912810436201942481f310ec21e88fe81e71ccc2a984da81e3407c81384832041038628790a681b7102c2a3847481ab190435840d387d62822068c5a90b4a3f6a067d0b706a63fba062c60f2e39030e7c480c198ea2ea40a68c9a800300042b540bd800211ea05dc00102d102de0008430816b000456f40b180021ff204fc0010e7d02760008fd28137000406a409980025b7204bc0010f5902560008188811300040bf408380021e12040c00110f501e600087d880ef0004add407380021f22038c0010eb501be00087c680db00043e2406980021ef2031c00103150186000815480bf00043d1405b80021c1202cc0010d890156000896e809b00042de404b80021422015c0010055010e1eb882d0f6100fe31a8637230100f63bb97688067156c349402787d22822011c0eb1dd5007633580158c92505a000c001004604a409982f705d2005454882f1151a1ae400e80270066298c07a97691eae1494026917f1ea900ce0138001004604bc09482f705d2005454882f1151a1af435c8201007a4b9c3c480631545009e000802302520ba435e86b9004e4b9c3c4803e804f005400082f71542008c094813305d22a44531805501ea3d5c2a185252af22a6c25c8f548047000417b82e9002a2a440878203003a080401180270f361e640218aa100960434531805501ea3d3472b8f571eb63d3c3ba803300be150c9c9404b8086009c3c7803e8087009c3cd874b00020bdc17c8015152e0ba454882f1151a0074011803d021a298c09a80c921024a54464402780020ba435e86b900961e243b982f7002a0bc400e8027040e0154927965d2d4a010c0448a9e80ab) (ReplayFast.packedGroup 6 0x429c3738832841b1ca402f42058ec25c3a026c64d009a20c20fed17f011601ec95e41e98fea50a431881df244246f43bf877b00be598402541df861252da0edc5ff0f8650dc3e783b700be1fdc41041cbac6e50dc1fa87cf0c5618a43b08757160601cc1ee87b1108e1dfc02f41c9acba17cc00087610eae05de3fb87ed00950596200842a82a3594c04a413d8e8220da059c77b1f9501d6059807514ad04ee053817b014200aa079c3930591018e337806303f501d60e5807501e604ec52785d502a2292209dc07501e619e409d8a3710a2297c3f994590cda213ca8683f9144a0594509413b80ea03cc33c813d2a56284c0ec813b03d10546a0f8a3710a20722079c1510a7e290c2a18a3d027a151c4e680ab02ee293c3998a1701e5063e4cf8e9a81e7054429f8a430a8628f409e8547139a02ac03a85d301e6115c29d873309b2063c17b8a1924d6250c0ef802e82ef01d42e985d51492115407941518caa1a044b8917702ee1dcc0ed8a4f02a204dc52f41518caa1a044b8917702a203a44dc813d087a10ec41493e1120228940ec95a11425076e32a868112e245dc0bb877302a203a44dc813d00ea10e42d185d51492076c1e681d91426039c52f93e127ae21045128a310fba16a40c09161046e08d48bf8e2483b725c40ed81c9817a297a0a0c7dd0ed502060409128827b01d42e989f30bc617745248a4f0ad204f452f80870c9a1f34b1b8596827b27cc0fe80750bba293c2f185e7147a10f421d88290cae07240a089cd027a14fc71789710aba392c480413d949215a403a85d3027907f603a85e31492177452785690bce28f42e986410279050603a89f30bba293c0a08a130cde072421d85471282289420e81fd12e245dca9e815083fb072403a85e31492177452785690bce28f42e980d5027b1f3409e41c980ea178c5248851039105062068547028102de21080b683e31dec03941c785ee0ef20ddca2712f905de21c843b0caa14c2099c3a725d9027e2b487cd132e17cc289409d8efe04da03ac0750166295c527809d013e28dc4288a5f0cda513c3f99459144a54341ea8a131286290c29f8176813f01d4527809f0dae297a04fc0b314ae195421b843d283e5c1452496c1148614fc17c89cd013e160c3d99777143e58941738a24813f02ccb868a56813b02cc52b81cb013a28dc0f4809d146e02cc52b809f0cae0b9c0998a24813b02cc52b809f0cae0274509882900ea293c21e843b16ce4c1c0f88383037627cc0fe838d1456055451841bb8cde060c8c58e1f06a228c204fc075149e297c04f86d7146d027e52f809f142601d4527866d289e28940598a5700ea293c07a817728d214fc2a1863f1486071c51e409f837601d452784210166295c32a853f0a86290c51e947313e6027c4c081c7808e292204fc075149e10840598a570caa10e421d897122ee071c3b9853901d2027c95e41c78cda21320ddc0b314ae18544b8917725ce03a40a8c439087603e632a8532813f54342e085c521f901d603a809f146e03e4a818a1281f3027c51b823b0166295c329807503b206ec52f8829038e03e41dc816b02e61f74518840f02a106ee0598a570ca606ec51887f5013e28dc20a823b0166295c32988490ee608342a381e8813f08ec0598a570ca608140dd8a31013a297c8de87f50ee61dfc3c19221144a027cbb48a1e813b20a4428809c840b08ec0598a57142608c452f82051222253ca9042318166295c329843d087210ec2108671249e4b9c0b580e90b62256443395ed0a710816509823b0166295c03a8a5f10522144200820504621f745188181075a10649b7968b145508ee0598a57039718fc0e58a488463197421e84390fc64f449eb422f8c221ada116c53f0cf9084e07d8212844751e4103821381ee00aa0ddc43d087206ea108c3ff1359083e20e808103e501d603a89f2841b10e421d8531127619f2103c0fb28e1027621e843b03b24c1a03ac075149202740e442058ca610f421c96ab01f221941e689be82a30dec1eb93e6813b02740b78a1302e228c420c80751492054432985a3040907c621e843b0cfe07c44b883c7078a2402102c16b249e07cc52f882910a2072c21b843d087210ec9838e2d1c6238d42558ae48407100453b89110403253c0ffc5470c2907f61f4839303e310f421d8305079a0f3c983416987820d6204ec07502a205a421c843d0ca616c443289751492507c51b809d14be54840e5c6412e0e290a04eca13013a543205dc64d017505a60b48a490393507c51b41518166295a098c283021901d60598a570262072c03a85770b46072203ac63f0cba20a42bb85a30d4e10dc21e86a30d3a1a9421c843b03b603e40a889490b0a160c0a681a303424c1c41e87b9134626844c889870e9e07c403a847d0e3a07f425584af095a3b520fec1fd1d8e130c76441fd898a131c87c4075816610e4309807521f63b1c024940a80eb01d476c8ed72546003ca05407580ea5b9c2e741f1816610dc21c81f10c26439c8688ebf00ea4a8a0f8c4370d461a7421c847d0e3a07c48688ebf097643920f8c437087207c4860881b21a507c625c84b71d8107260598437087238d471881c91c59072e098853f03e2072c51b41f18c7e19744148437087a10e421d8851080219f4983897112e60f144a9894b060a16c40d1858483df)) (q (ReplayFast.packedGroup 6 0x5b5c56e8b7b05ba1dc45b1824f16e9027e04f813d01b6309c076865508f625c4891963303ce08d464b447b885a1904b3a8c8e827b027c23d80db0bfa19542a38c91184e18fc076815b085a113c96d8c9712e210140b5866d22ee04f464040db813e151c56e8c9701b60b74631406b8dfe01aa09ec8031e5a12442e64077827a01da256c6411905027e2a384ad013e0fa432a84b70c7e16646168f3d096512de32a88f70d0225f44898399184a414c61980db05ba3082258d5c91839027e258863d0c8218fc1fb809f01b61664259c2dd18d1027e56e866f03ba32bc04f8ca8896312b4216897d12260e6456e947d1916036c16e8c60895b12b461188f70c8218fc63b967518f112b656e8c7f01b60b7462f44918ee6119c29b447b88f62c9c23d84ad092112be2a18b3e895b150c59444ab8a862dca248c47b09225b5c59183e911f1124623d849089370b745b14491adae2c8c58d86550d0225f448983992dfd12162f985690c9a0fdc3e6833b132e45749e340878be615a433687f3010e301c8a785c688f7151c33a8771089511e631f8c9088ef195cb59447593ee1cd450b447182c611447ce446b8a9a0a92230d03b209a120c248902f00923a2a22fccfb0bc62ef222ac45508be120cbaf445fa07e12747444455a05a40cc2488e8688a3539c596444f8cb25aba226c5470897158482b4443870a0c120aac3a102a910f629f8b148877195418244398c564d1221bc7490095086610c95750ec910d640287ff23d110c62008e12882343745658435219d103e20083f388165bea1e2c3c517fe0e145f943e58e561cc402543c78bce178c6fb4115883a04521e2c38d0726369a1e1c5611ced0f062b787b0830f1f745b3400d830e00321cdc54d2d610e661f489f486bb18fc1ae437388ce17321b7c5e320c10d861c985e306090d7e31f86411a010d763208dfa869314fc5c9425f8816097a158c2ef00c10a9632c886b10b90a86039877f15590116022841084d7306c2f18dfe835709ac095406180c20a84b83921103550a861ae82a1165e01849ff829106be0ac41a48ca527fe0a441528c2e86bf378c67982a51bdd0d76030866b0542192464980c5165e4ffc324835f0d16182c1ae435f965e4ffc2ad835d91623294148831918f62ebc6598c9d07261004ad582a686973d0479985811df50a86597806127fe0a4407189f106960a821a8c6490f2a1e6c8e488368697018432480e70f2a49da1a4cdfd1a1635ec06685412b7d0cd606682a4865f1d740344189871a0e4c6d1406199622cbc030818912860f9c1fa832f0692324c4288334869330bc1618c9307fe19640f58851224624242128cb318f60e141a2c1e9190d0ce64288cb2865f324c4288338831301845978c9310a20cbc071829103120a8419accb3065b1e0c7e5944f0c5254043f887eb065a017cb3042a185b22cba0c4c061192621440c4951d196506260308c9310a232cc0738773165e324c197854703d20a846528c5918d60a0c32a84dd03110cbe0308c9310a24fb4314832f289e32ca197cb2f065e4fb431497770ed204241618f5d2b8632cc0f48ca505860aa42a383351d5a30ba19ac4ef18f630bc64394ff070a20347a84333a90601ca197d7771966543407387a90efe1dec3e5804a862f033475642c98c821784224867d2f1613f2030cc93062e0cd40308767165e250c4d8906f07ea0b2462c82e3279a401c14a8c2f06370ffc75642c985922cba030c335062e324c597834506360cca01fd57b0c6a00fcb75806086371d9c327876d2cba20c43e0806d1d96012c394879f0a760c6c1974345862e0ce665989b12a1a039c3d4877f0ef61db402543358ee20c5a199c27918d50cbe0698c58865b01ccb814317965e0cac649831706222cbc2a395c30632282218bcb2f062e0cae071832985223c7218bcc93165e151c19482dd165e151c18b432999665d1482b431d8f36415a18dc63f19550c661f48c7a8107039ca86876d01050c5e1888c6b185e03acb5840838fd6020a18ac14d03690c4e1d0934686231904652430f92fa0fa450043038e2a201a16dc7dd148d0b6608482d585863baa165c44909f50ab60c0940f0fea2722150c3fd054101d61568074859304241618f62858f18949d342c584520b041af87730fba2ab2161c0ed01de3352148cca5019a31620b4c16903ca1f74454912313c223644848773052105a61ff838d02da079445488a722462364477890902d10a962a080ed05490aeeaa988a910ce198215cc0b91d350ade39a881e856310041ff8d0a855f4f84659407580ea1aa2156c07510c10aae03a850685530ffc1fe8cd4854f023cb4442a5911a532a151c4d10e264a6a150c3fb1b0d0a4e1fe897112fa234c489829187860b0a146c3fd0506543ca9142858c82034a13fc85104f109f62a38a0884f3151c06d4277871a553a139c415285909c60b6899484df151c136c0eb0812275211cd43d047201f496642698c1e500a133c64901890986074913284bf1ddc29f93e284bb03d47a542578cae14fc12ac4dd0fae03d43bb91308387588c715418d8cd6104c1f882a303860632127c53f04971ddc88b424987fe5b243eb424582123d8a10ec39504164222004c21d279a002211fc6411c5d07f638981fc847703a4ad0421b8436565211ac16b010d08c61fb877108ba) (q (ReplayFast.packedGroup 6 0x9c42a18655171e302c6cb835f19f21f5c00b91231bea25c404389811be50d7e6cb8add1bea002c1788d6a826f09c41af885100e20fe42a38503195201c42a38137089e1dcc25b8b692ed22d6a281c3f90aea01c45a0844f1a090d7e1fc857504e201c42a385fd0e6607241ae85030ace0d7c2b9852117cd0d7e5df8cd106be34042b58d048a0717f4399835d0392113c23840b1816602c2227c7330bfa19b43f98847103a2094829809d0ef6140c0e340b187ea113c02c862b10661d8402f80b12add15f642883498a8e0d222bac3f904e22b742ba857990a232a22bacbab15ba159c2fe81c90e660d742b9d6c10caa15cc1c983e9060a178c65145739b6a35fc6dc856b8bc6281a2b3c3fd080236722abc53f0a863762227c3f500b220d21fcc53f00e10d763e787c3286e20743fb805e84e301c429f8c8e827b14fc6004071827a0d74428827118de09c4038905328b20f541fc93d90ae22e84610844f0973178c634444f932a05b4630435d98c609c609e807104e22144227835d03922144b63435d889e30cc0e4835d0aad117e4288bb2889f19b422787f328b20f549ec845f2d82155c2f184b91945155e32c8a9888bf1fcc33684b91755113e5cd87f328b20f549ec85570ba6179c22f8733089e20722abd45907aa4f640e5865506be19f42a8c97d12260ff4611853387260fa421245178caa19f2138c0710a2e14cc32c8271039234cc6f085e3153109c603885170a6609c412b8de50c8219643eb912312e20724b61867c84e314cc20480710a2e414ca2c83d527b234cc2a88dc104e237822a8c7f30cda12e2299c071184d113e3e5844e8a2f2eec600851704ae302228bc66d17761fcc25c424b87260fa4a00413d849614cc1ff8659027a145c29c868112e225f4891891318de2e8423b95db14ee1f7462f8c610f9e0e8482b94370f2e207a29cc64118cd14ce09e80711841092e631813d8a2e01c409e824b002e07241af424b83920d7209ec5330a2e01c409e824b186514ce28b80710a66190467780171bc914ce28b853300e2519c15986808a6701c428b94670d0225c44dc93e119ed148600b8c14849f1904127451795fe04da227c7c1098506d63eb8ce482ab102422740db8c8218fc608409f81b6053463f4071836a2b74038885118de06d4038885115ba32a40da807115ba214404f81548a2b19f4447850c82ab19041fe865517660724b638c5d0cfa0fac4be8913084a0e341c98c8b02aa31fa289c3fd2c5d01c656e81b50cde144c633807118aa002c654407197560ff4654877727c2445c4e296c1122629dc0388c768a272b740da809f0c82144c32a8e2f12fa244c5d08c4b18de0fac2008e1303de317c1c6815518c1144e1fe86410caa093c717897d122658bc62e450d819a585a04fc2f1013d06d66478c6315ba19045d3866f0392324464b85e30caa1374414840b0eee19f44b8897312ea26e48bb810b108a138c29887dd01d2119c7538c810a1a31cc0b1814d071206d40b5961f0ba217341ea85630c56536470c88fe8a230bc45cf450f87d6109a286d4372b861f0c3e7874b0ec21d5c02f8c5102ee1ca4141881f103a0ed42fe8c3d191a08a4224850b857e501c48388da8a13441c9f045078a7e2e22281c7c30fa6012a031d43d00c51406184804a89fb2d145aa8017166913ce4fb95f484e3178c138436ba6b20dac1b485cc8093012423240639d4e583403144f195563a2a271c65527e11386314924289b719b479640639d4e5764031437586ea172226ac14d1741134e65085e1195d133e01a8826899b075c97c84d6806b134401a84d884a33fe41288eb7048e4292128c2511d5100d602496f0806300c401a824d04a6420a0d8c0ef145d00d601a909c834f069c72d419b8336396c74281b11d19131e81e9059090640c2262d17b23ea173225bc2ef013d0fce32c89dd10b90a1e0bb8824813f0a1c593809f050e520cbbb87c1098621445994287896e1dc416e84c7050e323c613825718c50a1e3b884b70a8e131c32b93ed0c5a18a431595c305ba5ddca4187690b3213142ff81832e76521c2e487dd02ee0fcc23382870e921dcc42289c110ce14dc29880ef09ba3632262c16328fa2e9c6488c8118e60e2426244c7a9065ddc3e084c3096e325a0d5c14d0bc606ac33e44b7813e2144ae194832eee0b743e084c3098e31fc1f48c3318de12dc1c884c985d63122263c09f29065ddc3e084c327da18a431595c305ba1dc42cc8851098e17fc0c194870b92119c63f83e91b1631bc6548c8b01de0e14212958303cd131e0b1947d078a31fc5d980db098b05342f18f8910323e42261c09d0166012a25fc5e7132912de1ff84b68977178c0a6867d064223a44be44b989ba03d4a7f44b7aa762172227c0f5089d12ce32687da89231f3c248449b89a2012426c400d86021fec20b83a1001a4dbc248c33f2ca646da242c7d30e5a209a23dc3fb07fa2d92226cb7f0a922e0220fc7130e0e136211ac675089901c62f987c30ad2592c242807108da3ef204fd5c3013d036e56e8cae813f027c06d8b2683cf195426e853f0a65036e06d809f03ce0fa458d83ff17ae1954b6b8e2f0ee22caa0f3c09f2dae2b7459982dd0ee22c841278b2a81b7027c06d8b392dae079c5bd80170935079e3b8945916ea107c29f8b63027b03d4b5840db813e) (ReplayFast.packedGroup 6 0x19d4593854d07ee570c3b4859902c6418482b88331f3a184c26588191d3206b481541118b52044410e427182e205bc676421d85de038c2ba4133829a09c2088c5a90a7e0cac32086570bba19fc4b889b927ae0bbc2e78133043a16ec08882f51875087609980e3294e0fc41d186570c82507c1d383c306025742099c6410cae177433f897113724f5c59283f1043a04cc590421d87e2195c2ee867f12e226e49eb8b25074657bc3ee941f074e124458e8b1f16465a4c10e449186021242195c00d0655173e320800d065617a417780e30b9d0cae59783ef0655035e06b93d68c4b0ba463146018a7e14222fdc53f0fc600922fbd3d727c231822d4c2e90c82003417c8c971926318c2ee85a88bd31034741449189224c222e5c9b9279e00022e2d65d0b7f00042d8c7610eae01a22bec82506f60de439a87292b0115be2048e8280c71f0440e400d801a018c2be856f10a2516c654456f8afa172c0068b2b096e31542b78211185651f464183fb0caa151c2d88e208b1f242489195a48afb17a40068c8e8adf0fac62a43159946178c2e2400d8bd20c54006806328b615bc1a7c57d0a0d0c56031945b062a2ecc18a85e9001a21445d3431580c615bc18a834f0b1e516c17185f68b1f516c599434f83920c54006856f0bd217ac0668851096e19d40718f0f0ac217f478885e319210c562f4856f096e018ca2d8c5d0ade0d3c006423587120c52006c2350ade16fc0068add0b1e08d432085fb0c020fac32a80d306de2ffa300c56f096e08d45cf45938caa164c11f436f87f6388211ac53f04690d761f583e916ad08d62b784b701c60d740e48f1d046a03342fe836f18ad0d762b786750392415c23885610e6617f41ae45fb8ade12dc03180e30bf60b9ca538b268bf712dc1738c508b1f51f4006456f801a19bc53f8062824b25f41fd838d226d003600681250bd22eec32080630b9612dc5858bb50a9a034ca2d8bc689b71dcc26d430f861e08fa18dc6e30dce5c3a092c06328b600342e58125163212dc5ef80cd0bd20c6c6044125824a214400685e9174d0cd62b794b6824b00342f485cb096e16fc32c86410d0225f44898b9f13c62e9a006c06328b600342f48c33024a2144613400d80c6516c2e585e9001a049403182e30b1e0cd42fbcc490a9a033425b80e31e1e07240468e512386132c78885e3195d0cd619a858f896e31741a7c4b710a23142006c1250b9617a425b80630392038c2f985f50f861f3c1fa943700be00343fb8005069e1e0478b883d06910d3ea1b87c300be1fdc00283f50f9e19643208f0f069e1e341ae8f170ba620f42c7867c8beb11440b18ef08be715ac2f5c851164d17a61738062824b0494a2d80628ba31004b1741258b9612dc07181250b9f166c58d41258cb208fc32c85cb096e038c0318971224626e471581c91e3a15aca1d95052c9a532c3b987dd02d603a42dd8313024a153423845bb964a033462741258c82049418985bb019a11c225dc3ed04160e5414c83d10975172e17480628b8f0fac62645c387d6307a2e0c14d04163e9a2c7c971224638ac64544b9880608a4b53407181d2097a031c0710dae018c633806318de018c2c78ba10a7e195c038941f05ea12dc3208063013e12e433e409f92ee222c5908c4b2a1230da031c0630b4201c2031c0710dae018c654858f096e018c03885c10b8e2b1406685b9283e2ecc1f880e318660bd463f8163013e170c62445158a9a195428a45c780c6163c59945c3ad2616422e0c4b718b916762fe859c88271dcc12ac6592efd018e03882550b1e16e42e3941f0b82170c1f884b705ea058cb498bab1856104c0318c771906328c620814d0452082c7cf45c3896e31522e0c4b70cae172c2e085c30bc6173c2a383f28b9f2dd4bc08b808b83076458a8bf917e21704aa945cb97ba35646b98d4d0bc65e022e3d3e900e1171663b97811905170e0ec8d731b9e36d4aed85c18b66229225fc549097d0a9e2f38a8f054d0f0e58f854d0b75095603885b90b1e12dc12a8b092c4a2e7a12ac07104aa0bd42c7941f0a7e058c25b865700e219d41e185bb2c4a16f65918b25165a2c741f682ff0712082c25d45bb963e30d462b81ab189916461058ef28787064475383a70b224a2c2fe83c284ab163c25b86570b7616fc2de82548b7f153421e45b98f9e1f0ca1b83b100be1e642dc45bb80e2163c25b865705ea16f458f854d0b7516f612b9625163516ee58f8c1f04da30d212ac255176916e63fb881e8b67102c41495a68b630724b60459d8ff616722d4c40b140d1686a0f96c08b3b0e9c35b459b9e3a16560668c1e8b2725c48bb84e28b231fec1d3869924cd163e17c80708b1b1c44ac0458b87ba573a2c4c5731e390f1e1e38c0f0bc2305a1bac3750b8d161e3eb8c328aeb15ac78e457396420334625456b9d762cca2b3c655047d141e2a3850688ef214423b41ef880207ba227c653089d0dae1b595d689c714fc27142a18d6a0a82290c5d5100108ae203822a87df12dc15841df8fde077a139c3ef04e50e7620b839c8a07108455b444f8c7e161a1fcc3ff1ee100962ea802486bf0eacbae42718bba517a115c171045504de32f9784810f0fac182407187f201c409b827106be19dc33c88510a86302c6fa8add010e414c0e58cf91be6372cbc08db086bf0fe403881370a8e)))) (q (q (ReplayFast.packedGroup 6 0xa0c311409f826600340a8809f28f606ac0db91c1056e17743208c97192232043f1817122a221944ba822c836f06ac2ee800d0266054404f947b009a19040db80e304e219f44b8897312ee23ac465888b192e2c9c4148c5118e60334a40822b1c0e30f464083ab05c63c246318a4108165a02138c5490a9a2e1c2f985f50c0a3c420dbc1ab001a01340998151013e51ec64b853f05ee1774320867d12ea042c4bb892f12e6252c465897112a645dc6398c51187a082c1ca81b71ff2481ca1593c5279a4864b2e8c910aca053425d834b09ee16120dbc55d191a11a404984dd0a62129c0db883d088e11240a485af1922158c32697668357003409981511926027e1f882f520925a4c17c80e3283e19041388653013e15ac1d0854d195e31fc0d58c488743058c2288b6116f616445aa409f8cae1774a0f83f10c82058cb49809f07860e842a68451163a2c8c592838f04161f8c7d08fa510263e8a1d0c6570bba190433e85bd12e225dc06688eb1116520461d822b1871027ea0f81630cae19041d382e70786027c2a68451163a2c8c1a2c20b06570e547d0409f8c82195c1e185dd0cfa027c14196250bba190433e89731296232c2288b2d163a2c8c2b284bb07da082c2c284f7052d09c617c80e307e20bd4a0f800d165e15341488c45011a41240b1969309923bec7268ef30172132c26084b508fa1ccc77e8ef71df23bfc2f194f122ce26d20a8c133001a5bcc1388c97192605440cb8c270bba19040b7840d14d212fc7e788a7115623bc43289c3190208acb4b87e316a216d400286fb1026202c4078fc91faa3f441c791ed25b1054661382b70bba20a432081d902de103453484bf132a2294456894b02a10ade1fa87cf286e0e8418087610eae573c03482b682a3323463982a702a23242153d65d0c0a16fa13bc069103d09c61f8800d2de609dc17c856b01c60b9c9f381971e0609c41534277a83e0fc400682f905ea0b9c9f38197054e09dc3dd87cf07620b562c5943684ef190413b8b1b185a308c60e854d03550a9e0718641165e15341488f031e1e0a9c67394c505a908d6af2823484ef177432081d902de10345348995114a229c456894b11de219413b8c7118f21f8ca4d4277905208ac64281518aca053427486268267190400697770b32570c3d982ef28f65b14649853f0cfa25cc3208c7312960542092c1250a9a2cca092ccaf026631fa043c6531c710136043832b009a190400684ed07d609dcaf181250ca6177433f897d1226144cace83a2824b321c32a8125047d09de0068087009a0cac276864104ee194c2ee867f12e225f489189132dda144c1968c2084ef0fac617865507fe09dc1a244ed8c823164329853f047e04dc4b8897d183e23ac48995e32a1a313c3ee838d07f605c48b1959c874754741ced5e318c10cae04380bb81664fb4bbb862929060ccc3e088470efe012a026c087009a02ec08782d3aa3a306205dc04d0176309c026810f0c820b4c19540bb8c82043c19585dd0a9a194c33e897122460bbc05d42d38bba15343298a110cf902ee08780e32756166a026c04d0396021a026c3a3010e1904006804d165e038c59386530bba19fc4b8897312960b4c33880bb02c611445968e1d1e02386c2b284ed0b090b4e0438641001a2cbc2ee83f1163605bc2b7970b24b23f645908b2505be0da421f9327163a5a4c35d404d810e00341ce82d31926190432985dd0cfe25c48bb89530ca602cca8680e70fba1c343b984e301d24af40b5915119221e3c02642d38aea021a0a1c671084257fc92792e703ba0fc4506925905a6050a2bad2e701d219c445c87730b250e76043800d05f21904649832d0739132663d814d19550efe4b89123077d055629f815487470bbc1d141b5836a360a248c8d50806318a1dfc7d7185d0e8e1788b26873b309c2b78c6285671964159823e85c303d4a4b4151ad0e3242088c3eb07d23552043c2e10222108c320800d010e043c2a680612a2e25f4489953118920e7462e851305c631ba043c2e10222190400683a302a232cc6458c5d0ca617741c683fb010d0546006811105c20e8c3208cb30ca6177433f897112fa448c48996ed186631742898c6f09220c041fa953905120efc1c1839718921f3c0a89526892319041d18cb30ca6177433f897d122631742898c6f08ef31fcae4842985c631221d1c64107460e7632985dd0cfe25f4489953109910b86088849101aa25f44899531001a108c08780610c82153423b87e30fba034c1708429189e30d41ce824f189512460888429092215d432085dd2a4225f448984012c5e2c7a2bac111092219042ee952112fa244c200962f022210a424885dd05d21904a90897d1226093c1df839705ee343a248c4290222003432b864109221004b178c588923242448889b9129e4424a9089810fba174c0008caa8853570c17043a385e22cba170c11105c203544be8913086219042a680d3189a03544be8913086254c41758c3885c30444320800d074612442ee82e1085254844be8913080258bc5ab44298b3211c2170c2f10c821774a90897d1226100417085c708510b8632085dd2a4225f44898397189a144c62f82e11871124663d83a38cae10c4488894f047d08761f4820b0f0e0f441904111843a16a408880e3164e529c628421d801a16a408880610bba) (ReplayFast.packedGroup 6 0xe4c68f42d587620fc43dd87cf05a9166e05491448b27367c6eb82291a81164632794208b1b082c65e458b8802367a276d42724110e8e1c991570a65058663e8cb102c23222120ccb52a3a30c2102c2e918da046412082050745124625c912d2d2d0e8e64483a3196a31f41fa83b70f9e076c27693d92bf632c46568c9f2d961f8c224858b071612422c5d0c521460bdca244205840a316a2b7c2ff1052224447e883d11de4fda102c24102320e8c10245638eee2932102c283196a158c2b78c8905fe0e142768aa9040915e610584908aeb082c695456f85060fa41fe8c8918620e14276850f09d2242465888d32b6651da2b1ccb50aa307640828c88899b03dc054802b0399090608c855118b60ff41d18283196a30c4103918b030251e432880e9145e13743bb87dd28620eb41be853d04820bdc64f949501564ad430884cc8aa30e8c62d803d1969140e1d6965d0b624cba1d1cc6d18b607a41d181cb18f913b6114849185ee311a1d1cc89070a0e8c12e849118610e8e1d18c8884e309c43eb40b1813a02c2274c401227109868c594790ca2098221ccf690c120edc055914282a7173421c80b5106d00ae0a9815900551396b2c8dbc899703bc0768bb6897f2e6c0b98ba489770ba45f244b5884e124648488d311d6140a199c65b28a9051e0a481468597190c26e853d05950c5632d84dd0a7a5e2208cc31505de0462123c77705fe47ba08cc31517620b9c5d582f90922046414d8bb5048e2eda14dc64906650466a25874b05ea2e84206866504aa04645cf4247ac4a2c2208cc283161203acac688a51152232c44588d90536046415e8247173912469fc8bb2862b2ec49ff831488670ff41a8c38b08490c565d8831517562e9c5cf82e90866095407188b105c62e8c20088b10c920d443a588310f961f049e6806d173a082c1c88f271e463c7c41e880d1e490d461a88b9c88b35a8cb99443393e22eca1a8c0d90722232cbb5431597620c545d58ba1173e2c241a89625176510a626e80ef0a82196ca18435186a2513218acbb1003a2ec418a8b9b174222c42148bf3007a2f62214cba705ee0fa4204842917920e44ada4429807a2eca18ac8b10c922bc49ed8315174d0f0e1c89490877f0ff41c282ff13320972082c38505fe04121d1c7d7070a09c2199d3db03190c565d18ba5173601045d74311870a2e92176c3852b690b6e27287aa84df5b3cb66843284ab2c240668b9e845b175cb0a420592120972056c0ad024a01340068ca5191e194c0e580bd03d231dc18a8c83185605c416d950c815b04940568143840a01e2056c2f9009a0b9c17a865518562cac620826f18cd027e12a867c810f0bb40a183f5045a049402680ad0ca658dc9ec950d0c7a1f74043897112a6320c04f8ca282870bb40a182d30249050e1168125009a003417681432a1a1f746528c771906323c0b8839908b22592176c22d001a065c0268ca51fb20b660b8816f19d108b60f48124831331dc0a68ca2824b0134006812503120c44b608ca92382214463b843115922444641894f2a2e0a9c0dbc54319310626092804d0af20494026800d194a32a42ee808708022d9c4be87e31226320c53b8c770257570c15b4125824a01340c480ad009a323c2ee804d05f2507c1f8816305ea32a463b8b2b194631040a683950256227c17788eb18aa5a4c115820b19060e9c7d04189a092323a092c04d024a062409b8cee8313049405685dd009a05bcae191c1056e04dc6f08dc10aca379420287e3114104dea1b87cf07ea570c1d887bb05ea162a092c04d18560034b79804d191e507c9f48314815b00340268ca4813f05c48a8404d809a027c320800d03d2072c19680ad0ca6177405d81252a1a1f74116897112fa23ac48981370312317c16c8c7083130e4c12e971b074504de626971b189d0496320853f0bba194c09b867d0aa23082056c1cb017a058c19681e90166108c2648189015a543419981250bc632aa092c64118d6195462c825d122614fc4be867c815b01840cb81b71f123dec2f383bd0352339c0568e5a809b14fc04f804d10a2003419c85dd0c82194c33e812512fa244c1768977111631741748b332a1210a2176c2ed056e317464582d918dd0bb663f8c6f05da3172092c00d009a027c19c88512eee0bc42cc95c30f660492176c39304b90b661c6825c856303a4a184271a24a09761f5977484ab58744b8414385da050a0dad1bd222a1634528409f836a027c12a950d0fba5474320800d2bc6072c05e96c51926194c29f867d12e223ac6408c7302e21242102c7cb0409095617c82d2836b027c196800d036a095403085dd0ca6190428382710cf9095604f81b505de038c006825505b20ac40cb8f0305ce09742ca8b1a84bb042412e8572856310543fa91bd27ce0e9c15895010efe0f5c1bc82f52b010b660b5817102de3094158c4150fea4f9c1d3965e84ab0ac459780e305220b9c16c41b585d2095417c800d032e0efc2ee86530c8214fc33e8971224606d47158c26877f19046798dc502da101425f8ddd0aba14fc7e643a182e205bc67241b78c8214fc0db4255813e003412a434b8a7e2a6212ac64105f219543fa91bd2a021dcc12a85dd045a09c64b89123184e54642048c6284ab33cc12a8d90836f195463583bf0cf906ae0b887e322a105461148ff08267)) (q (ReplayFast.packedGroup 6 0x133421c821b18d6319c6308c6918de194c2ea885101ad19de0568ba08cdb081400646378156571210dc4210ce2086a266c419060251e41cf81810dc2081c266427f839609fa10dd2e7249e57fc07b802b011201e41db821a8c4f14fc605427f820e570c13f83f50c4e21448e089432d8232a465781db0f9e50dc1db8cb30e9657ecb658ca10a92112426e94070f3624c47248e2d0665189e13f86270eaa32a43e79437076e18dcafd8caf2d9632842a484490f36438a313c7550016189a13fc27f10a20fd44a180ad0bd109fe13f8755010e2eca13fc2b70eaa021c0068b9f174a2ebc1f5827f05ee2e7232ec865293518de1db95332b9a18248a180a9265908162ff82048c4f093c62a4205840a05641028183014a073a2fecbdd049e2f7a1a6d6c1194632bc31b8c568527253c33e427f871613a2083c10704fe0a4cae18b628527041c13f95c30ee202ec5ba824f16f509fe083827f2b86317a13fc3ef2b8609fc1494107820e108c1a685fd16c60adc0e581db2dae11ec5b28b6f238201843f1885116d61754a8945fd869a041c59184232dae2c7c15b81cb03b60fac59991c100c221442fe434d820e0d343138c5e8c6f15340694627876e1f3c62581cb0eaa57ec63785392d5a034a1a6c10708460d3431388510c6e0184149cc7f2bc602f4073950d00e631c463c87730fba5b04149463795ba31fa149c5d5052518d62ea867c8c4f108c3138061189a18d428980bd122231e44a785208c6b313463f8513121224444dc894f27ae1484638850318f1189e56e827918fd0d3621183b70f9e0d344289637238250dc327874b03b6018432981cb195e32a431395fb0a9a03341648ca08c4f35dc6bc95fb0a9a15ac1648d70869b072c21181db00c20d34311c63d2c6d0d3632987cf076e0ff415b87552bf65b643408e2112e20fac4dc82c198ba4f5c627429381de151c28b89710526234cb0e834d0581086633883b700f21f4cb1882188bfb0ff4329842b22f224242ea89b9172e4f5c5c145f5929e145a18ed1790a9a17546fd4107820e0c7442885e905a62fca2f4c1cb17650c765848ba30eaa50dc18e854d1755041e0838419084619d4af180ad0ece1d54b83864f128620c40b183d728fa01842ee85e90be7214463f45e9a0c23e7440c880b102a184c815837b06f2154c0d6807d0f3e48cc1328e98820f041c05687552e0e17a44288470820f041c2e68c5e820f041c42885cd0bd302b40398c7e8b9b1d5405645178a8e145a083c0ad0eaa041c4be8913223a144c3b88d48820f02b43aa84230b9a041c2a395168b9f5c1c63c410780c20fbc33797070ece193c0b189431f3a0f5406091292bfe154c083956724064a5a014c0290a1d17362f38e8e8b8f0ffc75e45bf88124faa2dec55d2c8d075e0eb9485104d16a62ae96de8b1b1564b50458b85fe08a4a0a817306a905d628d91b908b605d22bcc611227d158e75b8eb9092a3aca285c3d725a513de09692e686b704a497343599f223dec0d48e5a85fb3b3cab8848d1d89091eab096f08023004400794dc843b33242c68ce0824f049c97340b385e202ca109c93305950816a3b817d042502ce059875518b602cc09b8205194d06ae32e81aa840b081410e8247080e158c05996370c7a18a4a1b87610eae1d2c1fa93d90f9e32546568a7f18da0a0c17e8cb10f8605dc02f8729103e20741da85fd2b0e327c22484f70eee142a17ecc6d05060e34203865d0fc605c48a8895512ba232c47a878706b60d64104958705fa47ea2b1c205043a091c2038c9518620fac1c6953b2bb5091e05982b7191108b60b987e30459087617c821d1929081605981cb196903f63a286388167316c07e80b3040a0ba44a1807305ee36041eb83d51b7a347c3bb803d19c251cc2a88dbb09223692102c0fd05f236b40cf82051b6d09061f682830ac502ce07e82f901660904174894300e60bdc1eb83d528e615443df8cb518da32246238247196115461d686e081670fb417c80b310520904327876705d25a6441887b30af2103c17b87bf0aa2371c6c98d3105fe0a0c10594388aa330c42a88c6c8af309043b3894307aa0f5c17480b301fa0be417b8c950ab205841d68c3118da15e46238283072203d43bb8a2f1ece421c3ee91488167090465a80738c9e1d9c41887c112860f543b680b300e6586c025424185f2325407e819f043b08146534161a40e5a12085d40d0a36015442540fd85f2316c63e8c95043a2ec407e81c9017a32246588cb50fc6058207ec21d0b522ec464482ff2ce60e4c0f183ed195a16f463680fd083a09042c583bd0e6a08d4658961f02d60bfc1fd8393084a0e8c523890d0f661f740859641103908d611581710bb208d22c5c3930b1516f61f6825d121623842bc83208b53325410e82e90b5116c63ab876100be05dc19a45a9976216c41c985a88b635a640e48bc5032e388c64483bf18d916a60e3858b82c659cc7c440dfabb647f406f421d85f2087227bcca70a7a327a10ec2e9043a325227acfa110323e8a10ecc5b05ee2ec42d48c7d03d20874299825d0b15087610e876d2e0e087c0b185b0843b242c4658c4704160874b2e874b0f0e0a0c636421d84162434085890b11c2232c3a981632ce631b46538cad043a0a0cbb68297193e13d427b855d157a3ec22d8d6731f0a082c62345a9872e) (q (ReplayFast.packedGroup 6 0x6161fa87cf106a18ac419881f2ade08320bec3f5075e4bb20bcc3e51045056e32b84010955022e2ae808a82b3378c2ea8de0822b23dc0ad8c96810316547508cc480b305cc1fc402b85d2547400983f501020c040c0839f030a54e49008289046e00ac02c408185ce004c33a83b70f9e04543aa8179076602040be815920ae151c29f8543171d05f6adc856082f31f3c00983b702f2141cafd902b0a8e2d341c5844c82f31f3c00983b70cea57ec2254081883a05e4a67808082b31844057873922da208c2e68464822b0edc33781830bfe05f408a81592b8e0d02135c63f0a42159494441018f3620ca009c013061a0b7406b4013861a035c19680130eaa02b418680d71d86117c5d34013a3820c3406b832d0eaa02b406d800d00260c3406b8ec302022f1c6048c1b04d60ffc14f8173056e2ffa080c0130eaa02b406d8101056e00342428bae82031d5400680132de619fc4b889b9015a0c3406b81011736568c206829f2a0a05ac3ee8313174909ae083826a890b1754242469587ce250a21dc3fb0875184ead18c96868732bcad18c8484430ffc2028bf4820300345d74013861a035c16e91c10eaa003418680d70c26040407f841d07ea1f3c15b8835286e18a43b081f7002646dc441976104420d0a309c30d01ae107489486292c6d10f63208baa84df5b3c13796cd15a25d421dac48b21f1069e0d181a684430ed4110433f8a8e10f202cc41d03ba246402c833e81af04dc06b45cd8d5e1aac40344cb8baa304225fc4cb161d12162428bc087631054ab483b1155a1dec3bf87932ac6012a06bc5cd0c26035c30985cd045a06f404c86952382072c1fe95c3056e12fc2424695837a184c2e6822d01321a548e08bc08d2b14844be89130a26570c5da46138b9a2e9a25fc63f0baa12fc14f448597f6568c60b422d890a08b43098485037a026417c9705165e30bc62c8ac51949184e0ed86128d1b4dc402546138c261212325c6570a861422309c591001917a62f1855188161ddc33644858eaa154464985e90c260edc3e795c3039657ec62c86411966121464e4613809a2eba2f4c7550aa232922e1c0ad1825167e0438c128aa31d540ed800c86eb005c65441d3a2f60dd2045c7330c2202acb6f88250116074a2a7c283284914e600b8dea8973331c2f08cc28957170c8bc44918c7e30b2242c54901a5116e2ea82c982e62652116c2f907dd06f662f80b7816e02640de82c905de08b221cd5cd2a660bd499642f38bc2153c33e422d98421f3c0ed82b718de086cb848c6b18c210341168c6485ab0bcc16a42c984e606f213fd41f1a8d086ea0f8c68831f319405587330b7a16a48bd82f7031e30da0ded5c3016e02640de8c2084331ccc2d441bd837a072c10bcc63040b214463741bd83b60adc0e5816118d506662a482c882c331bcad18c60828b18fc634410bae0a02b205bcc5f026e02dc2e68be501af21442f440b782c22e8204cc0d7016e026408595031af9042e8248c628133051417c8145021602dc06b809917c90516169810b816e042c8248be12e0a0492085c0b701ae35f413f8be4816f06f40cc82f901ae02dc1028145033219d4085420597de01346d4414583320be40cc80b701ae05141788d4a828b02dc06b81451b5e066410c8da9040a36ac32b853f09ba1ddc141840b05ee50c468b80e928f2085a102c199016e035ca3b80e90eee138c46e82048433250c3bb83d707aa0bdca398d170aa236ac10bc4911b4101c60389476840b51f46d084b905ee345a0ccc199037b035c05b950318e50666169814482eb559cb99414581ae02dc63997050871049e2a384aa816f081405b821b040a02dc10c8205016e1e8410280b7076e01e4242924f037a085c17d40b7840a035c29c82f104e6493c0b592e701d2108433895ff024e2f6c56e80792bc6039c60287d317ea004c0cc87732a1a02dc0a287dd05ee2f4425c88d711b6219449b949b09c6300c600864b08b6167a093c27301332b7405684210ce257fc33a80792bc6039c2ac86af0d561ab4396876313564bac17b812706b6146c0ba80990dd6064c3098e9f18790f8e39783e28cdb0a0c32a80ef0a8e4824a1888db0c3217d229cc2d3040b035c29c868d05f20812266c543191908162668c81040a324c64b87772d2e270446c82f10cd91a3629c80d720920edc59387cf0eaa4704a1b95fb191e3244ae18c8d2d965b6462880e3089203343cd8f328d135adc4aa46878baa176c6ed466d98a212e417b8c3c8a73412429c465d8a8e03bc72185168a73035c5d3827f8eaa04920b0c755010d041e2ee85d5182d035e08380d718bd042e56e810a820f035c0b08107249e05ac97380e92ec601cc073950d0ee61f7463b8c7b09c602f449f865d18f1041e06b85f304fe058406b81070a7231fc32a93e10eee27044e188d9129e31dc320825f0a7e03a433d94790cda31342cc868598f6175463c466d85ee31c425c8c388c6f157431b4539a8ee31fc0388c7682c3035c0b080ad1745058629c80d7020e19b421186750217156421080e700f2578c0b0877f0ef61abc39687632a1a493c17b808b024e0d6c1de80990216184c41341618ab201e439687d10ec6116c17b934302c21bb2336cadd0a73035c13f8439824a2e8a13fc0d70be6035c63f800b0ee2313206bc27f020e1d5433686770a72) (ReplayFast.packedGroup 6 0x59541dd8c4882770344174819d27ae271448980250aee04ec13f83991a8904ee06882e9033a00941f685770436084c63140cf875a033a068c2e918dd01ae035800b1b7d01de389807681075c1c012406b8bb6192a028c54319410096012808300a201ac6488c692afe0bd44d58c852e2e310a035c051010600940358c57165a31a4289890f111614340398ca28107020c56e80248107020c068950318a10346a81805101060344012806b00c2318c2ea95e31902039c20187730cd903e6a8e8098810701ac21180610a4225f44898025010602641f4839914ca0e72041c06b08460184290897d122625cc2b2863f004a03e41cc8083055a313a041c39900d6108c0308653004a58bc1e683cf11fe0ab426e8083190503e6035842300c214844be8913004a00ac626962f07f60ab463840d1804a1084338806b165e14844b8895301a22c9c0fb816b028103460358b2f0a4225f4489817b00a35474012c02500d6315c6578b2d00a254ac64884012c5e242448889b922ee253c88487dd067a060c596841d232e03a42a3842d0c2a18642e9837301f101460128caf00d62cb462b805105123242028c025195632bc0358b2d18ae00ac63c8401013658bc642890912220eb44dc894f22120cf40c087dd06fa32ac028917d1886151c1c880d10c29009609d802500d6063ca818333192d063ea818b2682f72c7c2898b208277009407d809907d218fc0358655092602da07dc3fd080231ba05bcb33163e002c59040518752514a012c06b1eea0094a818060804b18fc7ba865500d6107414f867f12fa244c4b889b901f651e40c080512a062c9c64b8547004a1f741d682cd06f90146035802b016e0fa40288b1f04fa3172028c02b00d602dc32a867f12fa244c2e895c928f203fc0c08c4902f604ec1d4820f039a0754028835e816f02dc62640fb8c7e00ac16080fb2886051e64b93d7190103ee05b83990ba2322a05bcc7f04e6034a035c0fb00d6315c05b89d918d255fc6428261013103eea81806b2ec6276404c957f01f631ac62c8c8704c2324a07dc63f00d6276403982b6819f1064111409ba7ae10bc1cc406b80d6026c6348caf18ae002c05bc2f91921026e035802b1eea39fc295816b18f232bc6428cab05fe47c41c282e5192101c632a8c6b194a0abc1b8823e80d70be404d82e90c7e1954038947928fa0604074806b016d01c604d82e9013218fc015831301f6033c05b85d30bc251dc074814700e2097c6474071801601c20a3c0990602063a04dc2e90136096c05bcc9318d632cc0058c5881370ba431f85d50aca14844b8897312fa26e44a58913016e462c10381810ab21d9c31986290c62138428e8447013616141838146816f168c05b85f7192e144c637433da7ca31a2199cc5127ca318a130c3ed04c10ade32a924f02d64b9c074957f056e0ccca818c8e856f493c0b592e701d20adc199c5d50a7e137433d897122ee254c29a954129350ade04c83e918ce320c130c3850969084e1c284e880d7175410982b700d60984180c53f18cd01ae41485d5068e19ec4b880250fbe14248bb8c6703ce1374199846900d6389a109cca90a7e137433d897122ee03e423384690c6e3282038cc5500e231620c7cc6b031e31940c183bb015615740e881cf278a3fe2067c655019e320c3008c60819f195415b840f019e084a15bcc550c02312a109c3010425033e32a8909137221044218777019d084e207867b12e226e44208509019f1f7463581832c0e17fc8bd80ce81f71954189802b056e32cc109947728e6060c2e985e101f60f542628ca105ee02ac3999693005e3122189c02b056e175432982130bee270c4e2894f122619ec180853f18a90c0629f83ed18ce323c6418385084d084e6548c5d1916325c63783850a7e084c28742d599520b2c65042b798ee026463f8f750a5631ec2fd8c70853f1754a21806085134f941738c6884e7151c59142238302166c0ea86e1014a0c1c11141418282526a130c28304c1096e4fe947284272f2c33d41d19896082c61b419d85d2026205bc2c118b1028610989728057188c0ce830d00260edc015822d01321f3c05085db0baa4704afd8cfa81430c340e880a1033a00ac1168653013202dc33f820d92fa244c2898c2683a309cc0ce830d00260edc0158099016e07442e9820d18650286186802b016e067404c825b19820ff400983b7045a194c3e780a12bf612e4255425b833a0c34015809904b609cc665425b833a0c3400983b7005608b404c80b70872331c2ea820dabde1f740c2419d8c460674186802b016e102400983b7045a168c8e081cb030a0adc3ee83430baa585418981731901067600983b703a2174c16a819c83a350dc3e795d4833b16442d094370f9e0fd4186802b016e102400983b7045a0a7c0b5819d06025d6419e825b2b9d0676204829f2dde05cc592415da82a4494289402b802600ac17183a4814312cc1f0864d02ba0edc3048a23074a15b48a181d1014206720c3cd630baa35920bec56b1aed00ae0158013041a1244616817d0baa076c617417d8056004c0be8c27076e072c0c28187186508361fa801305120edc3e781db056e1d540e5818510665b043ee85cd0eae0834189c6590cfe2d9c4b88cb315a6322a144c01302fa076c15b81cb1926184c640420d8ba6209c39a87af2b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x2cb2018c15b0282063c01880830baa006c1dc822f2e121f743d487cb00360b9cb8280e31e3a03341488c67098603ac9998ca88107006cb8280e30c7e5bbc173858918cd00c60a0815b0106174c2ea8b2f00360fc4012802b077208bcb84873305ce1b5c2ce87a90fee017ca20862b0c52074c17a9693006213f2041c08300360fc4015861105ea05820c7c14102b6063c012801b2e0a038c0ce85d50ba6006cb8280e3004a3a841dc822f2e121ccc1738f310f523d1c194859d0fee017ca20862b0c52074c17a8f2b049a30720cecea10c223d120c7c141004a2c6a041c01b2e0a038c012802b01062c8c00d863f031e175400d970500560ee4117970905ce1f743d487cb037a0ca426180eb08d64ccc6dc418fadde0b9c0de4161963a5a4c0b0417bae0a0c6c22e415b803600941dc815b0bc218fc1f8970525da05ec6148c652db20a920bdc1411651056e0a0815a82c3082c84c415b80360bd431f801b07720fc4b8292ed004a5d044bb815b111605841708b2082c35bbc61b8c67147631920adc977111630a460e8c2b14762c6a0aac5bb1905050617c801a827730bc08ac5d51859034e141897112e62404465829909de588205bc7330b7901ae17b80ab0e6616a4308806a815325cc470801f87da082c00f403f8cae00fa035c1b91d3d00fe2008304803f0e1cb3c401b803e006c012803f00d5025e320846a80d704241968b27184e034c08a403f804a007c6138097003e00fc0398c96807f009400f8c27003603a4a6588ab13864f84312402f81525a6a00fc01b01d2009401f801f005e19641ff81eb224624244f18b1f18aa19041cd402f81c600bc58d401f803603a400f865907fe07ac891890905d201ac1f494910722278c0c7403f803603a4015803f0cb20ffc0f591231212278cb458c4c807f01cc0128c1f007e006c07481410cb20ffc0f5912312121a54215406b805605ec626402f81023c7200dc025003601ac01780e3164e31446138c8f019a56da017c06b003600bc05b802b2dae0d747238b2a805f009458d8c1f005e0fac09d4115964e309c6478641022901ae039806a8277151c32a802b184610b4710897d07fa244c61082e3096101ae012801b00d62c9c61380d3822a5c1c23c406b804a006c0358b1f183e02de0768f6280d7006c01f8211003602dc0158b230eda0b8c58e821f2d2900fe0128b1b1866151c20080d32c5e12444888767129e00fc09d8614803701ac05e801a812f323c320815480d701ac012815b05d2325c04b8c6304ae323a04bccc1199e025c677406b803602f40354097841a159a038c19d18fd01ae012815b003619d403580ab0aba193430380012cba0724ae2841f27b21d843ab867322fe0f6c773809680d70ba40ad801b0392140c038806b02c20acc1ba406b804a00bc012813b00d506761058c4882b75c1c00d413b9852176c0e48c2e805f1904615401b82b6067409d801b1ac60ba46c78409005e379c29c87d701ea22a446c82f71a5e153cbb484db1b8500be01585db1bb61ccc05585bd0b52481c17b8d2f26b200ba00dc13b0baa17840ad819d005631cc6288c8d19261ccc055855d2b8a16f4236846f240e0bdc61e820b05d2318c4fb823d01ea006c640415585d2055209dc15b033a196423c813a833b0094613415582aa318a0adc01f0056056c0ce8c4d18aa0fa42b382f712fa30d448983c283730ba49ac4059870a01620cec2490cb206740ad96c105d206e41808680837325f448995c905ee30da0cec15b005631dc2b3897d05d2244c0bdc5130379056e015815b189a0fa40bd890929220e440c7c2f7186905ee89182e90fae312a0adc15b0c7e05ec484851305d231a20bdd12305d21f5c634415b87fe5b241ff865903d61f5c0ad86810a525a3c4dc943b05d201cc637415b87fe06ea00fc141004a30ac0158c23003e159a0a0c073004a307c619800b05d2308209dc67f12e2448c09d401f85ee007a09dc7d70c4903463eb81bc810700ac611406b804a056c619402998a215642c697011879009e327880b0eda0cbc418402580d6540c014802700c207240124027804e151c0148083004e14fc595402781a2020c62a8c5d0c82009ca0f8024804f00ac626802718a10346012941f0106009401580d107da182432980010fba140c09d8141191e320432095108283026c25680d2827732a464b8c8b0c820dba068cc7718e60a1463f403f8c0e00fa067c56b172501de10d8c62805300a4035c0bd004900a603580250052182406781c9190d01ae041802900ee009430480cf189e01ac06840cf8a56033a068d41f190101ae012860908460fac17480cf18c2320c3e6864100021f7488489c5122601ac21383832bf501de01480250c12034415a80cf191500a6012813b028200a40bd941f00ee35920bdc65702f6101c01286090732172c484402982760094014941f192601de0dc9472805304ec0a0817b004a0e1417480290c12077403b8c6a82f700ac04c86c318f50506012813b0c12077465980778cde51cc0c185690b92488c32683d500ee18ea09dc02502760ad404c814102f6507c04d8c5082f705049eb89bd105204ec15a809905fe100c72096808283009409d82b50132194c04181411aee507c1878d688283009409d82b501320bfc304941f192e0e14287890911d600043ee972b27ee) (ReplayFast.packedGroup 6 0x96c0a8409d800201c419c8001192501c61748001024a01c40448c7a80e30004092807103d202246498319055230bc63582ed190d022604e945907ba0f540b085b12c7a130a038c00115ba578ca86924f0fba05ac6498a47190d01ae23c8653184e32441248634808718c4021406582c62ecc6578c4903760534195405d870e0172000c2f900010176204858a806f307c1058c1c800300043e791c10eaa5b0405685a3006e21446478ba719220edcafd81852d9632342248945107e084a01bc001286e1d2c3e791c10eaa5b0405680890ca632bc5d98ca90baa0edcafd8ca10a921124bab867c800300044288089006e5c1c0568bb30002022401b97070b3259743b085030c1221446548c8b0f36214463f838500ca0eec29f81bb043e3fe201bc00110a2022401b810702c631fc6578bb307260534056864f0ee21d9c62e82f7106201c40dc84f4806f02240008851006d01462ed85d51bed00de3298c7f195e296c31f85d50aca014429d855d0ab219f46508ca912e225cc4bb84dd089211a48bb89531266252c49784f909f614c40f38a830b5e16142c184a70d9e1cf401b86f9017e017409c87b500e9014665785d518fe0bc405582f7037231240dd806b00a23fe2055ccaf0aca175431f8653195204d465087330156184408a96df2c8e0eb41dd926b272e3a7c62441358c7e1524224867d12e6252c2c28583063e3fe49cb902e8003000409a970700f504d6000847905e201ec32789430ece0f9c41882f70f662e9c6398c91187a096cb4380f7072a0c9a03dc0ad174d00a68c893bf00f607ca000c0290c9a4fb43e686090a0600042ae8733015656e4b6f800924d6114c61e400180525c1c6478c8d0bb6152409a8c8d0c120004b2e864d27da168c3cb89452caa11a41dd800904b64242014c17f0ee21db417b821f18e600a40c984cc82ff05fc2ae87330156591c9cb819385ee324412f8c3c82ff1a1c23c80890ca6323c6488c97191a152433e897122ee254c108413585e20bdc646825b1ff2481c90c9325278250ac09a8411274a1e7a08ac5650baa1ccc05586112bf65b7c41296470f66119c3ee84470d125aaa07bc14d1921022604480f700260cb403980bd03d202b41108193041e088c0208ba281ef022407b832d017601cc05e81e9015a081c3298ba1175a08345cd83fd0baa08f207bc089174e01cc05640a5850605fca17408b8aca11a416593df2d5502260e5832d00e602f40f48089011602942ea85a30d0a010464240a587fe029429f8c770082320a052d6c10ca619f44ca897102e6448c3eb8c6081175b04124808b013f1754648408b8ca608b429d85570e6602ac045964707764e5c126408980e602f4b6081e901760cb40e586530436022404f81150cfa14fc615409f92fa244c60f8c21184a308c1c2825c811301cc05e832d0b46543407392e7249e07f43ee877301d203dc0b58089014a086413096c1036e027a130c5db0baa326a0dbc53f036d027e329809e847b493c0b592e701d2039c3b9950d0fba09844b28c4f1906318414184dd0479098647888f310ce256c310421b817a01cc2d1821b0aba1ccc05582190116591c1dd939703fa33c465c825f8baa01aa0fec1fd2a19086e2ab8c272a1a039c973924f0fba1dcc074816b043505fe3b9852502fe2122116c6530cfa25c489194151b8208b46c1425b98a231cc1058c3c849b19f4035853f1a5909264b89123282a3202107c0db041e2f8c22d8be88447194c5fc823f17f5064e05685a301b619d40c98bf5044608ba11fc5d5045908f607392e70ee60ac2117c405059108b6320834a844714fc0568c008437194c10d895910ce138c29b84691bb1086e34386530b6a526c2348dda8427159426e8653105223fc49e8955042315942ea831508d220f4b5541bb80e231720aec30d0ee25c1c17b8c5102c632440dc85c1187904f6039805985f20754043805909760754043805918020acc108405980b20cb409e405983aa0844006808700b22fac15981ba80b3084c0ea8013027a084404381e900b206f45ec815d17d90166108865907d2016409e808703aa07a45d24213817604f617482f10279084617c821103aa021c5cd421183aa021c17882e9040e2e9c1f4813d09ee0d6ca869535031e00340438655042607f41fe8e2122f208442e985db09b2189a09ec1d5010e084c111822d043604f2116c087121226e429f93e11829088e0438655031e1a044be8913174e086e04385130bf9084e0438ba0842314fc0dd420f8a7e2f9a106c53f1755081e06b8099177102de16e801a811757ec05580b725f2022a0fbc40f1b2a100c6e4408981124cd20eac2f10035074e2ea826a839b00342e141c58c7e0bca018d7070061042e0cf810a837700342cf41b985e216320cec33f0231036e06d8118831f02b421e41618fda0cd20adc6ab054105060de8d8081af0c3406b4125861a08b2070c19f0249021e0cf8086809b139c02640ad833e02b2041c4bd01c100c630181c4804b32a404b8c6e8037006ca0f8031004a020c663814116ba006cb828d730c8211ac1738d46810700c4041814102b631747228b1e82b700c4041814100360b9c0ad85d52e0a038c36b8329163d056e31f8b1f2dde312a041c031004a307a018c03100360094041970505ce30b4b608ca308d6086a041c0310282)) (q (ReplayFast.packedGroup 6 0xc10280aa80cb0e1403240ab800600d4631407797b621445ef4003806a000c4288c5100ee000c4288035021a01045d380e12e0e17a464840778006214401a8c510006214401a810d00ee58946474077806a0fb4001840b10a220a408680012e0e32442a385510eee175408b806105fe11d464040038006010403b809f81c22eca03bc003021a010401a8c9717665c1c07d85332d8e32bc488863f0be9000e0208c5d021a010401a830d07da000c64b8ca901f60334320828301de143428a8885110e222c4699177119624cc48782bd03ce0a5c4b3825d044e120410481bb0706044c6504003808200d464b80fb2e0e32bc52d89b10f66250c1ec876d021a0c3400080ef0006018423a85ff19160e14535828d03761dcc39a83bb0eb20a1a001c0ef0caa151c31f8283089e17540a7814b0cfa04b4336865d12e225f406587750006234c48982ab057a097403888bd070a498a01bc9b10f82250c1ec876d2e0e1d9c32c885d00ee448c3b989710eb2012c6578729038a1e7c2a98ca0806b0bbc17a80352e0a000407183f1061a5a4c633857303a23c1201ac2f505de507c1f8830d2d260104b8280e1021a00042d080e3006a00345cf8b9d17662eac5d68baf07da033410588290cae15342ea809e806b0004b8280e307e20c34b49810d2a060ee49f480350102307401b8c25070e3c7a01ac10d10ba229432c93e90772507c1f8830d2d265c14020803509e602ac2a68ac52d3a30d40428ad904a102ae0ec8ca918aa16cc641409f9c1a1594069867c806b010401a854d0156027a01ac85d224625c44538865195231546518ca52dfa01dc0e28565015620f464c96ab0a761cccb84861108ce00d2096ca15111e145a092d6eb2bf90436020810d024a039c02080e10002540c5844129875a01a4412412580022c6c0008b2100020434092825716550496000804116650436020970501cf00042f58b3280f31694002407790ba03ac20484ec80bb10140b9861713290106020814300820004b8281e90dae507c19680bb05ea5b0402e8b1b183e04ec03c8c2080bb1954211805d00ee0a442a382c3140627e42028d8680ef5b042a380ab00ee039c63040abad820fcc2ea96fd158a315a02ecb2f16422c9402e8b1c813f0a445014079850603bc28b897111a630940868c1c808301e4a8e80410002022405d80bd00e601842838c63164e11e432a80ab013e19f2055c977111631442868c8e80f301040008089065a02ec05e81e900e601846998507015601e459e8b7d1716039e2ea822e8157141c6998ccf1b1e175411640798a0e01846998079045a061c562815880f334cc6788cef02663302020c0010082022405d80732a3a07a4056807900c21f2c09480e70ee654343ee812501562c92092c001033a150c29f8b8f2b720bea020c1290002022419680bd03d201cc030865508f62e440208b69166e2d945b5853f08b5010623d812d172201045a08124825b2cec5c1823f170104961f48385008210945a18125122104a6000808900c201cc0f480bb065a04a4a8680e70fba1dcc096854718c202ae5239589015504b61fe854701de02ac62782830852320a055c653070a02ac032412980020224030807303d202f405d832d025215c40968ccd1a8636141ff8316825b01041c28cd300ca17542fa89108253000419681090112018403981e90176151c0778129025904ce2ea8514825b038c0aa8eea82530e140208065121e222c0409612824b1754149411781de0a0c163861e8157291c48480ab022d044617183bc820f0fa47d540bf8d56154c30883e28157169c436409da37a1dec54383ad0fea106ca0d8a8b0afa1cb4280407187d20e44bba406587d258fa01ed0b521561274755402f8c221582000c2f905d201c401e885118de01c40008125007a214463f803d07fa21440008125013a00bc00682f100e207244a189b105ee4f3403280ab1766041c299403d8002049404e802f001a0bc401e81bd1a8a2f940e489b105ee03dc0b193cd2f06345201ec09d007a1fec1a38001024a00bc00682f1128626c417b80ab000a044405f802f013a00344d88001024a0bc417b93cd039204560b18ba704b603dc7c241118fca214c4e389a881570f5c3fd81912bbe142c40c836a807b318c000812518e600bc088807103ee0004092809d001a0bc40e4894313620f9c17b87b3279a019441480ab19ca00f46ab411180e207dc0008125013a00bc00682f1013207244a189b102c60f9c17b87b3279a0ef4032882901562fd46ab8d2301ee0d12055c2ff08f22e9c6488c5101ee0e242f1813280cb0ef4032402f85e200bc4288071013a11d42ff8001024a044417b80ab022a06f46718d211b4e55dc219411580e200bc4288c6f00e200bc4288c5d00e200bc428809d08ea17fc17b80ab18920e4412e81079212448c2c340ababae0004092809928e651dc1ea885118ba2144b498c4904163fec09681290cf213c2017c2f100e202740008125005e250c1ea9473015606f46d780bf99b600f46a5402f80e20004092802f015606f46d78cdb04ae36a2055cc6318a201c404e84750bfe0bdc0fb95d7190230f41f6828304520e1c714856f192d00be038809d08ea07dc2ff8001024a51cc0c183d5005e575cb498c6328ee3144647828301d219540558dc90eee14fcb0440ab987a) (q (ReplayFast.packedGroup 6 0x3082038c10b173501ae0358001004a09e458d406b804a01460098c32806f004c637403580025c1c2cc801b0ced0096000803500360094b83808701c63c7412a8baa806b1664012402b80020d82012c001004a00d401b87710056006c0b18f9d00a206f426a8c68806f004c3b88c6f0002006c02d80132dde00dc072405b802618fc6574035804a00043b8802b003611c2012c001010e00945848677012e016c0e64025ad8219640ec800100360fbc1fb876900d600d4012882910661ecc8378c6718d217542b284eb03a500960098001004900d600096c1006a025cb7e96ee80d72c84000801700bb004c599405b8002021c06d809709965bba028c00104f101363d988348083570c01540138002004c03980868027004c0008041027a0b4a009c001027a010419680128083000405d801a806b000400684b70035004e00084bf0489000e00082ef00350006020800100a201743aa91c100060b7401a885100261f3ca1b83b703b61d2cafd80610ca601340558d771af206646b8404d80a200d4428805d0eaa016c00987cf076e57ec00182dd238232a41a680cd00e100d602e800305ba01443aa80e1238201043e794370e9600d40558d6100ee35a46b183b70cae57ec0cc8d5e806b01743e780510eaa03848e0805b008200046478c91174e03341db81db030a57ec03087dd0d0e022c646400380ba47043aa805b00a201340018001013201ac4288d051a0e153401a406b800602640268041184d017602880a480b7027c028c32d000606f40e580010006013402d8051008202ec05e8073011232fc66f809d19ba04cc030405183962ce2026c04d0a8e0282026c04d0082000405491c1002604ac3e781db076e01840c295fb0fba0104035885100a20174645406b83c601aa054c04d014b010400185f318e50286026809f8082039a026c1cb009a0104001800101760cb405e8073011206f42a3806110ba22a4445809d07e617546da850d1a9d0276320863f1b6901360e586590082000c000832d017a01cc04481bd16ee2dd411f8060808304dc04e80412e0a0384001804d05ce081a026c2ef009a027400197052a06337417381bd0082338cb128cbe809b0274b82800300020134a818b38813b04dc177809d00060b9c0de97050082027c6a682571aa902760018001164501360018001162201345ba40418396016c00180a100820bbc65f404181425c14020800301760cb436b80bd03d2168417a81bd013a3542050d7050082000c02d832d037a308c04fcac518ed027642e80eb1152229c89188d911de25c428b85d51ab6344c0b982c48083000c0009705015a01040098b108083000402d809d165e5b5c00180bb039602f417a804116ad0276b82805b00060004058945b286a2ce45ba84130379016e00180f88083056c36b841500060004050853b013a0b9c0de804116722d0425783b12ad2016c39980bf03e21e7a020c041114e219445488d90cf2194c20a80030002027c1d887dd014a05cca4d85b5169e149c09840a597061594052409f968e027c5b8409d8006000404e941b0c2206d409340a18ca6000c00080a116722cd45a18ec3076217542b281bd036a1f7433e8283167625c4201822911a6254c15e82bf0a5e16ba050c6530006000402088a9224623644b8867d0ba6175404e8b77169e2e0c76181bd013f03d4098404180060004a0a804116e23b0c06840418006506c068403b875609da01ac63f18de30cc65483f3158a17541f78c5c800701040018035014200ec03b809f01c101de16e8076813f00ec01a80410ee202a201dc0a1008203ec428809f01f6214414780a1006a000c020830d00021d9c13a89b12e0e1db41eb87b30f8201b476582e30096087c394879f0aa602e41e380d300de08dc01d8c4881f7028401a804101f603845d340fb806a02841478003061a5c1c3b682e3043e0452055c00118a221440be40a18082028400182dd006a02a6628885118b90286086800100060b7405480e3006a010407d80ab2d82045c4288657191e324426e80cd0142323439986110226018450b8c81080e3c4408d82e31879046e06680a1191a13747568c27083a465c074811f0236221c4728933003e15ec27d40a18142071208bc0a901565b040208035021a000400182dd01c6325c6578ca90caa033426e80710e6618440898061142e322c03283fb121e3ab408d823b1865044e2ea85650a2e383c708930480e3195416a8ca1126601c2055c041006a02a408680012cba1f340e485030e9601840898851191e0334a3f80ab1272176c4688c8d01b256e461e4113992e32a46458641019a13fca0e8064821b010401a80e681f700041a740a980060b7401a80410ece09d44d897070eda0f5c1ea87b30f8201b476582e300961ca43cf853b0aa6032c05484d310a232342f08c908153010406988510cae11e433e8c3d01523202069c30d192e322c0dd8a6a81970eb4034952c81571904a3f978b0a2d01c64b981c4806b0b9c001c041006a085c001804100e202ac4288771013d01c6000800307de194c02080ab10a20fa41fe977727da1dc43d9863d0c9a32bc1a48ca90baa1594227867d029225cc4be894b1226160c0388425089231241c18683194102ae000800307de194c01a810d00824fb43b8863d0c9a325c64885d5191e153498040038082) (ReplayFast.packedGroup 6 0x63e0009672831700042c94119800204620c3c0011789061600087be83070004b4c418180025a0a0bfc0012ccd05f60008bfc82f30004aac4169800217b20b2c001170905860008b6c82bf000466b415d80022e320adc0011b1105660008da482ab00046e941518002371a0a4c0011bad051e0008b94828b00046f44143800233fa09fc001186104f60008cea827700046704139800233d209bc0011bbd04d60008d52826700046db413180022de2096c0011b59049e0008dbc823f00045d8411b8002303208bc00116bd04560008d5c822700046644111800235d2086c0011acd042e0008bd481ff000468f40fb800232f207cc0011a5503ce0008d3081cf000462d40e580023252070c0011969036e0008c9e81af000452940d58002329a069c00118f903460008cac817f000459840b78002311a059c00116a502c60008d36815b000463640ab8002364a054c0011be102960008d0c814300045cc409f8002367a04ec0011bf1026e0008d98812b00046b7408b871a05b41ff80eb02d1021e07f809480f73e3c7c984891f1901de7d880719f7e120c7db406b80d62ca429e8b2a80d715042a28c9880bb257445685be80b7229c432804080b31924345405396920e3c5be4051821e0552026c001008e1f8c65a404780023222020c65b0aca175c6f6403f800202ca01bd3bf23224b0cb5481ce806b1f349e4965c80671d9c4d884e103165032015c00104390096000968c803f175cb24401b8c1a00ca00bd5fb0ac1004e0008214801b0a0c0d840038002000a005c1ed16b1000e2ba8d5c80030004020800305ce003432b800b18e61004009800b002e2e8c0708001006a3134b178911129e26042e7400d8016004c63f400b806e000c174800d0016005c0018001009a0444815400b801a002c00f8b2700362e9c2ee802a8037004c000801b004a17540a38c91138659d44a780d5191d0036035800c805700fc649400d8006105c005801f0ba600ac01283ef00c20034a3e864f0ff600fc023856906761f34b1d97150b2e014c933815f114604fa023c0470bc62cb462b80f31859011e0008b09173639145d6403f801a2e9c2f185e700e23242015c01f0bba17542ed8017175a0a9c5d4400b803e002c00980011916325c17f83e907320e1448588e1002e5b1c5d980e10bba179c659809d1941002e00f801300165b1c5d980e10bba179c0158cb28017004c000801b004a0fdc2ea85db195e32841d687cd132e1dbc3af806925fe002a015c0471941007e035801f283e005c015801f2e0e0004043818f013e2e9a015c01f002600ac02e8bb28057004c5998001004a01dc4b8897d0a0626e44898c8b0732507c0a3401f80f60004028808b0056009400f83e9009a07bc01f891104025b5a026c3930621007e03d801f2e0a11e200fc07b00a2022c015802502c60fbc327801f2e0a000402d401f8cae000433f897311c2000c5d28ba7173e0fc416f8835173a1ecc00f402b809a000404d84010cae000c642863f005602dc5d2404d8c9e004c00080a112e225cc4dc80591296051c9eb8ba507e2321431f804c8143000429097051921022e028807b01161dc4000801b013e18fcb6b82031759027e20083e90cae00048bc408b802e058c9f4808a809b0134b43408b80022e9c02dc0f71f390146009805b00a20fa4045809f004a0f1400980010876322a04fc3e900b60004329809f07f6110a045c05107d2108c02d808b00c251f40098001242e30ca045c05100b6000c00980010ca619fc4be891308ed014603d970500a101eeb6080010116195c33f897d122601ec1f4816480f70004001803500360b9c03d408b8002021c00180b70115027e0098c8a813b17c4b3f963a813353641be406b85d2000a01bc2e7000500d616e8002802f000c00080b6801718140bc40038016042c001400b8016000c00b8099006e00d421880010cae24444a7898100d631a201ac00b18c5000e001802500162e82012c001003607541f74003801600940018ba0804b00940058034804b00dc005814518c631a4200801701320fa43298024806f002c01b4025800227b2005c001004a09e40054077800207fa005c00b0216002c0128657002e0264000809d00ee004c0708001033e057204ec00b004a005c04c800127c227144898431164d01c60238c8c801700940008279001601c417c8b0880e3000400d82ef00170094000827900e2027404f80250002002c288409f80e22c2404ec02500b200040ea824f165501c60388ba6812f0604392407180020754593402580e200940cf801701320c34009800102c63e740a68cae80e30094035c01300bb5c1c0704025802600945d9805980021dc400d4025802e026400080590116006c1f780710b320fa41fe865300d60004009805900ba0c74012407180e2022e0098bb280e30144a81801680d7004c3208ca880a3004c64b402580020ff44f34017802e30840288001004a5c1c02c405180d6014400b8001004a075406b84910816195c6118c2d005601c461340778eee092a035c017004a00040ea8b9a80a3014400bc07700d6005c000802500b25c1c0a2840d037a1964634802b0216318a03bc017000200940ea8ba080d700dc00bc001002e000401281d501ae01640098bb318fe5c1464b82f1072609c462e402b87d200aa012c02500d6)))) (q (q (ReplayFast.packedGroup 6 0x3c247058e0701420ef205ec01900ca242c47082ff07f60e4c0098025007e0e8c19087b3041602dc4d880e303ce382c70380a185c60282059c19f002616640b182eb02fa0ef40d680d281430efc056409f839a07bc088401b807e03ac1778019008e034cb82803f03de006c0449705007e04fc071809f050606c204fc3ed07120bfc0cf80a10e965c3ca2087b30c9a058c0c78e03064a381446f93d5013d02861f680a1053a06c2050d70501aa0fb417f88c9119e241c43484ff0a1a186c30e809f815a23eca8e840701c1022601f80be803702f417c80890cca0764173809f008e38ac45282ef0036045c0b085b30261006e177883b2e0a006c09981f10269006e17780ad0cca38ac45281d90b66006a04fc0890cca4704009814702ca38ac4538865035616e4597408985ce078c0cf809f02da061c0448148813f0bd40f1819f013e0594050816101661054a2c822927fa065c7e3409f85ea5c14009809f01da037c0aa815b01f21504331826c81bf101400981e51152229c46c88ef01be050416280fe81bf105450e87dd155a212c3bf862928823ba43e0805e813f06040a4809f024e062c0f282ff07120d5205ec03f02a202f406f82dd003203941c687471212448caed80e081bf037c075c013017d037e05e80f50392034c0cf816302da078c1c4818f1f123dec1de81030e6a3d2404f866503861a7c3ee85d3103a02b43d980eb01be057207ac40500c2546445388ef01a608ac070409f814203ac04f40bd82da067c0f180bd03960cb4044810902c6065c7a58f7b031e03d20a8c15103c60594009815902f2163c299414f902a1e7a066c0cd0231052e7ad8f57092a3d4a08ec1b9037a06ec0e28ec680e301c4700410781b214f406b40d9834212542448fde81af05cc16c8dd081a3065c0608ce71ef503360b1819a80eb192401f406787820c2c0ca400981a607f406c81f701ca02dc10583ed119a233c4658009118a238c496890710d2242c0688067020e0c82033c7b50f6e190c05b820b01ae139c147810f01c603340a7814b0b0215fc0fc80db0122152cad684a704b213ec08e874d0e06019c26f807483fb07dc07280d9016e082c1f688cd1196238c4858323020f0f24a9140099196242c08781f701ca02dc10583ed09ce0a3c07180cd0c12002478f83ad00b6011a06cc10f03ee039405b820b07da139c14780e3019a036414b874b07960f44083890b121e23844458321246228ec06d81f92cba03420fcc5810afe1844790932d1e6907de07281f3072202da0f9c01301a507c60939625028107be05f81e7819a03520d7c1e7193106a60d481af034a393a0d4ceef035239320f6c5731b3507460e88faf1f7612647dc41e7839a2ca20e8c1d11f8212047da41d1891a07420edc45d214e20e20eacf431e6a120c79b41d3835212940d78f8283a3120c7d941cf839e0744887847f21d50746244848321c1073e87a90d7092a44020ccd0ff21e6125486a4071833201c47d881a31fc101c6241849500e2068c7f240ab84860ae2054c1cf0156102c05441cf88020ff404f410b8122023c08541cd819a006202cc6670bf201620e2c1bd09123b520dec1b90376127c2438ec88377128c25083b480ff01fc1c08435128906e617e9571094a123c87741b79f0a3e4c2228e5b1f0e01ec19841b59f8648ac06340118c06182c8eb801108c5031e063841115962ad20d0cfeb1fce11fc7f141919cc2399424a8e6882e70b640b68d02829b05341cb838f1b810536696838d1a4d039e1ac80e7034206bc7e740e79d1a069473940c78822031c24b847f1d91031e760848b21a5022e0bc80ab081204e202ec62d259d016e1fd83508083176402040358c0619149e986930c62155401a402d8cd6192434885f910320eaca6c92f507aa07e455380c70a0a519200cc01901ce00b419b8c1e8033039c00c860f173d00660cf805b061a039c0168c1f0cd64f4c00c92110c92315c0b18c5518a61a440a6844901063e2a02dc0e711623132016c0e7116231340168b9f0c1e006c62883ff2822016c58f8c5d2b4a448c4848107186a1cd41dd88250fba2a541718c4a80b7039c0168b9f28222c7c5788c4f0b1e0192016c19f005901061c9814d07a500b60738b9f005a31642f78c5700b62c7c0f180ed0bf22c7c5cf80e70d26156c629808f0bca3a3422c8f58805b016c58f801b18a2078c07385a302de5bb445488a7242200b4433886518a6317407685b70bbe3cec020819080b7039c2af869300b6010462c405ba8c6039a020c01b18a2039c0b796ed114e2194301921118ae0104629401b836a507c00d402d81ce19a4a148c4f183e316432f8e2b114e2194454886702e627c462580ed0116314400d876b005a1f742db8c528037039c00d818d183d006e62b801b036a316402d82e71895016e32f8b9f02de039c02d8c5d0cd21dac3ee805d22a106d6073866705ce1b5c2fc8c4b18ba4fd4a928b1f0576315202dcb9f05ea30d4073921118a606d462a864727b631640b7805b0b7d06d6073921118a6199432184dd0a7a16ac1368c5928c62c7a00dc0e72822506417382f500362c7c29d8c4b186a314c0758409012256620d8c2e7015906b60c78f88833b102407584ed2a7d06667f590c903463efa0c9c4451ce606b47bd40f5827603d40a04191907a4182000c00109c9) (ReplayFast.packedGroup 6 0xf5401240238f2a1e3c00182eb05c6004401f8001009a285c030800d0c2259743b980650f96202c22e92570ee6008c00c80970e4e031a032c03f142e01841d68611106220cc40f862907aa5c648a08023817e027c0718f0d1e1e3c4c2448095013606740a140038022000402683ad0f1e1e54006803f00ca0bec01182d1059e26c441983d724020704001406580220004026800d0c2200fc3c780bf0f2a597416e93ed046218a48c581090176052c06d404d8f1e59740068011000204ac0b18063009a0bbcbbb877105d6206402ac1191f1201541cb839502590156079839301fd0136008800102561e3cb2e806302c6003401f802109ce5c143b689b11286009c3e0802310320f5c1ea80051f263e5417d83790de61b1c12186390e3e1cec8824021800204acb2e806302c600fc05f80e3013e3bc2006c021002200042e2812b0f2a00340318a17075a20944a294fb00310036008803f017e1e54010800103d2013417182eb075620943ee87fb128a53ec006404d8f2a008400880010b8a04ac01f804d142e0eb44138825128a006408e94472be20742026c0bf02c602e4022810b1cce399424f8e68808b02e405f80b10236023472d4021802200042e2812b007e1e5402684d909a202fc01084572906133c071809f07560eb4022804f80c63bc2010c011007e1e54026849b0002171426896bd09b21c9c23e812b0092013cb8287711286193c011945d07ae0f5417d82430756028c057966506ee058c3fd870d00aa1d1428e930f01ba49f401080631f2a3e4c7c38f8d0da622ea031c11f00b7063c069404d8022000401f87950e1e0134b8287710ece1db44d8864f0f82008c02582fb0e8a0eac28e88252dd61fec975404d802200fc05f80010b8a04ac02687cb2906207441380e3013e0db41d6811902c63c0c78881a51de1013638780110002171401f8795009a013c3e080230096016c41283a707560bec1fb93ed0c5e018c0a9836706c6566a031c2472535016e3fd82470545013e0088001007e5ddc40e88272e1e01a41d5877d05f5013600880010eae02d4034806280231e5434980110f16205497a401180221e3c97a4047805a05bc0838069039e16b40cc831f0a7a3372020c0411f7611fc7da404189120102016c0d90059003e0078224805b3fac7f084831fc90046301860f0c161e5402c93ff116219243e587c11016206492b878f02c620dc1eb83d50032004417b802d04ca475c1bc8007008e049428d4047823201ac0384041892a3eba016c0c7240e44fc22e8281009e03f428e40118f2a22c402c860b0c061f2c01180190c921e3c41b944b24ae4ffc17d801d002204bc34880c700661172008c2fb0c1e180c0b1860b24ae20644058011018e00ac28d87270a1604640838070805710fc0da402981720332012c37906f618e43a287aa801b026c04a800d0139008e3e581b2803f1ca43fc8781046e1c6200dc6030b89006606d8649116231d401a801f16520064614866b053603143478c8d1752058c1c980c3103200b497a9409187e50ac05c808d2435006600f8b2901b619249ed8c9d006a326c2b281d90cbe006c134860f19421a4c4149633115a542c00c401f81b600d400f8c292822006e5d480db0c924f6c64e88b118ea326c00d80411919007e00e80da8037036c4588163175219249ed93e9031a034200cc5551931004e009809f1e09004e076802a8007038c83d80be8003006c08f80890002007c00182ef0112004c00c80d307d2039200cc01f01aa0224000801f000602dc072804700b624248bb80a0800702dc00180130013006400480d48007004c04f810f01c60fc417381b12d263c1401180031e0d008e11c943d004600aa001c2290006056200fc0730ee2000404497050052004c00f810f030a1d9c4a1876d136200941ea83d90f8205e42128909121e448c44588c701c20bec0368ecb00961ca43cf853b0aa6013402380db0122048407482d7044e49ac38a8259000a00ac3f1964d00c205acb03404dab4a03ea014c7672e0a043c3aa8185004a1dc44a1876d00e626c41ea83d902fe1f0407082fb00da3b2c02587290f3e14ec2a980b7021e007c212890f118e222c48488eb008e036c0488121024603a48cb82d700c2089c38a87e304b241b41ab829505fe04d2012d70501c9000604480650002022a00fc02501c90006087970512860f54a39806113620eec39a80b305c602942a9802925ca14ec3e0807301521dc41ec83e70eda1d543b3804d0f2a4dc402587190fba202c05e8085014e118c28f80c92b0a048c3288885111626e448780ad0002051400f8136817b0eec0eb8280809b043c0308227009a0384af980ac800310944738000814b26c43e0894307aa01cc3b887670c9e5c144a8947325ca572c28c851d104a013c2bc408b85c601943b88089021e0194b8280130ece042405d8f5d0116060c273824307761cd40398f511eb6029433181eb1152236405680bd2412043408a8385026902f6363873d220a2b1a05dc0ed01de057a052c13d0226029409c813b020a057a04fc10f013d0196032808881670eec39a965480cb0bd407280d503e6011c0328909121e45dc44580a10032143417180ac81430b7405d80ad0cc2038200dc03f017e006c00980b301a6011c072803f003202f40c797070726067c00980e303ce)) (q (ReplayFast.packedGroup 6 0xc0a792f4803f000c3b380230f3d007600280010c06182c001801c8013001400080150c06182c324800300121a44019801d88ba429c36d92f480130074002800100b2065c00980150c1602e430193ff11621924348816300660464071801b1cee11140a680090a96014a00ec00500020054301860b00b2004c9ff88b127f2512ca6b97052856205408c81970172038c0b1801b018e451c05580091a7a346c69c8d3b046a349a00dc16301c604640cb8ce7018206bc7774015800a1a4c0004013800a00042af8693000a00044588649002653641f881c68027001400086030c16157c02c801d27fe22c43248013106e250c41a81db0232205417482f72856006c00a819701a200b49ac92c31d35006e00280011162058a00ac0010abe0bdc17c8119003a065c9ff8441002a0024b7b80d1232201ea00ac0d7029a3df2009c0050002180c305855f00b200740cb93ff1162000c1f383f102c6004c3cf8767214e20b417482f70232207ca24942b002a3a6c220801b0012053401f401badee46440db401582c6065c1bf802d01a1004e002800107ae1ca440a880f25ea017c3d88631002900262208009002632dc0b88cba802705bc0b68d2880133dfc7c0400580121d843ab8069000a192401080132822007c00d8729102a206c02f883506120f541bc837b00fa019a00dc009000a006c3b3801f0c16429c009855f05ee504402c8021004a00ac017403f991e30ac2e38ca4804b004c002801b025650440b18013001200142af82f705d21d843ab80690c92007c012935900361d9c30590a72822046401f8019005b00b401d81a301e100fe00980090ed204ac002855f05ee0ba43b0875700d2192400f802526b2006c3b3860b214e50aca08811900b2008440c802f018e148c947803b0992011c230403b808201da017c005003e182c00c40258a16026200fc01327ea0012009c03b00121d843ab8005004a00bc3b38769003601a409581e90006007c00983a705f5004e412860b0bf24fa4009403b80121d843ab8005004a01a400183ab007620943e0921100be08cc38c8fc306f9007e00487610eae0014012802f05c6007a017c60f0251007e20b8025000a006c32480090ec21d5c03487690ece04ac0f480030f360b9c02c92110d261a4400994d90c620f5c0ef805f003e08dc03f9190804b001432480090f2e1ca402f81df0c621a42010c0090f320024002801d05361da401083ab05f60084004812b0ed20eaca158005003a1d9c071801b04ce058c20c866b0c921d843ab806900061e6c345860b29b249448538057004a0da416681fa804b0f6420c850b010e0b5a010c005003a00243b3876904ce04ac00d829b0cd6077432487610eae01a40f48003104a207c30585f90f82017c009823306fa1eac3cd805c8027429c40f88250232058ca1580b90026114400b802500420062012ce711cd639bc72e8e69107a094c5aa402181262c7200bc0e31dea397c7d68fa9093a06ba009c0b901c604640b1800d0026110477a8e5f011e06ba009c0e30232023405597651ca6451c75a81ae801b00341cb839518e5003661c83931879001601f80090ece1da43b0875700d207a400180e3017e027c0028f17002e3c72004c12b03d2000cb2e800d00124ffca4193ed0c5a54dc0348013075a058c0318f9d1f2e001400bc83d01c1004e001800d0012520c01293ed0c5a54dc02587290f3e1dc4034882527fe0bbc175965d025600bc0b1806300a9003600182e9007e01d42af92f5106e1e7c40b800c80130094b2e812b00060024b82876d1286008c1eb83d507b21e7c9b885550aa6012c02680bf009e0eac296816300c601140858e5a8013016c41b86490012005c3e5800300261e7cb2e812b004200bc094405b8012009400b87cb0096000c009879f2cba04ac1eb83d507e220bc0278021009a0eac17d801f046e156c03f93db23210136025806900de0132010c0e3017e027c010404f80d20eb4065804d86f208cc17d40178006004c3cf80e32cba04ac97a80bf013e00841d680168043058c02740098006004c3cf8009020220c41ec8fc48013000c009879f009a19242b08003009a192435a80130f3e5974095802127d20022026c0030d6a004c3cf965d0256510402685610012008630880208013158423e80bf013e038c03284c100b6058c057800880cb158423e80bf013e038c03284a900d6016e7888f131e163c5477886c700b605a2035c1632d52285c8bf4065817e027c07184d7240e4be47898f051de23c34728805b29e90136001883707b21d2431983d507ae004c3cf965d0256156c026868f07561ab422e86b50bf2183c405847306f20994013c16301c611540608026809b1ab422e83d90e9218cc35a80e3043e1a3c2fc860f103211cc0b180b90232487422a8441004f06bc7784013804a04ac00187330e5a1e74394873500964fa417d801307be192497a8749102a18cc34540258f82077c315883080270bec20b93c12cba0a2c3a4862d0c6620c441b8817102a20241eb8379059a02fc04f80e30052462c0098eea80471ca439680031362250c3e083d90d1900463a486330d1d000e3c98002801b205440483d707aa15f2001c01100024fa40088001009a0eb40068611142e1e543c7965d007e000c17580230eda26c44a1864f004e078401987c107ae) (q (ReplayFast.packedGroup 5 0x38c5028018801b001400080070c1e192434786330d26000c39687290f2e19240064011802a001400080070c1e5c1c2aa80332a49003697a88370f820f6421b400981022c6a003c0050002484400280010c92001c00494d71032004c9ff9705101a205c17a941f053622c40bd93db0172065c00d800d24d609ba004c0050002002497a801500221e6c0184015800a48440004011800a00044588013002211449ff8009136204640c481cd25ea1d5c3b080e3000e0ef439a845d01820054409817700c225142ef81d4802b001400088b1001226c408c80110312004c22880c1011e4ffc0e680e3000e0ef439a881d1ca2004c92880068023001400088b102c6002497a87611362001c1de87350022182c22e80190f3609ec0c880151f62128c7da4015893a125c7df4011800a000400492f50eae1d844d888b1000e0ef439a881d02ee004422e96bd0092156c20f956080230014000800925ea1d843ab88b1000e0ef439a881d02ee058c008855b02ad00464a281d10031002600280011162001c1de8263000a0004324800710321f043e580030012017c025883707b20042004c0050002000c003880d0c92206445883bd0e6a1c64b8e8008801f0734651400d8232058c006800f002a074c73484991cc100567e08e67093a3eca007c0e302321144047800f007a3b6c72a8e7906a60142007c1a51cf639d41b28e7c801b038c08c8163018206bc0d48efc801300140008649000e206445887cd02c64f6c9088693032e4b0c2aa80e70231001e004800d000a00042aa8649002a001c3ce8017010622c40b181190ab6004c9ff82e30172003c8d08026802f00240068015000e001400088b1002615542ad82e300510056004800500021e6ca25400d800a00043e686032cba1e5c4134007801a001400088b102c60014000866b03ba00242aa81190ab6004c32493db0d1e001c007954b2a9a0f5441b88350eae0b6a007c445034e064a003c00702ea07d2006c005000200242aa81190ab6004c9ff88b10c92000c9ed803500c2065c0b1800f01721cd490a80830019003e2228193074205c40b7839319b1003600d816302124b0c078800d1f1a3d242978f968013001400086930006002439a879f000a000400f805900264ffc458860b0c06007400a801702c6006c01d9147258646440078280802f005400280010c06002417182f5003e004c458800127fe038c2288109001a421200ac00500720002006c119001a0e4c07b400d823231c41c68c728013007c08c8013000a00049ff88b1002a182c30180b900120a6c00e8021001a058c08c801708a203040478562804300543cc80050002) (ReplayFast.packedGroup 3 0xa000432480070c1e000c00487291022205c97a88350f2e017c021868a8013001c00183b90022005400280010c92183ca0893ff116200d49ed8061006e002497a87cb101a1174005826f037e55ac263400b81c606bc78880791e19002642a80008007001400080070c1e1a4c3cd8015000a000401a8011000e183c00688270f96117432493db04d220944a2941104ce4ffc458944b00c2000c00981af0012002c2eb84c6801707640f6800f18f2033c00582411705000e00280010c9220dc1ec83d5000e183c006928d27b609a44128303002a00d4a0882671162000c17182d72d4647640b3958e8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35351 : (runProg 6 (evenMask 217) (s35351,get4 s35351 0) p35351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h62 h78 h80 h88 h103 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have good : Claims4 f s35351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3042,(R (R Z7407 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4076,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5003,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2279,(R (R Z5970 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u65 Z130 65),Z3376,Z7496,(R u65 Z130 65)⟩,⟨Z1039,Z4228,Z1039,Z1039⟩,⟨Z1820,(R (R Z5127 u14 14) u78 78),Z1820,Z1820⟩,⟨(R Z2459 u16 16),(R (R Z6779 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z343,Z3594,Z7785,Z343⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,Z5278,Z1950,Z1950⟩,⟨(R u49 Z2590 49),(R Z6916 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,Z3767,Z544,Z544⟩,⟨Z1412,Z4840,Z1412,Z1412⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨(R u120 Z2820 120),Z7180,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u124 Z3101 124) u128 128),(R (R Z7435 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4132 u14 14) u78 78),Z932,Z932⟩,⟨(R u93 Z1595 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2306 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z175,Z3434,(R Z7560 u128 128),Z175⟩,⟨(R u88 Z1122 88),Z4294,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1836,(R (R Z5156 u14 14) u78 78),Z1836,Z1836⟩,⟨(R u49 Z2496 49),Z6800,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3641,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R (R Z4754 u14 14) u78 78),Z1328,Z1328⟩,⟨Z1976,Z5351,Z1976,Z1976⟩,⟨(R Z2651 u56 56),Z6952,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z567,Z3843,Z567,Z567⟩,⟨(R u124 Z1443 124),(R (R Z4907 u14 14) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2188,Z5587,Z2188,Z2188⟩,⟨Z2893,Z7204,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3234,(R (R Z7456 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z988,(R (R Z4154 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5079 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,Z7688,(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),Z4386,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1857,Z5211,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3684,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z4775,Z1357,Z1357⟩,⟨(R u39 Z2034 39),Z5411,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2713 113),Z7013,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z600,Z3884,Z600,Z600⟩,⟨(R u29 Z1469 29),Z4930,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z5654,Z2225,Z2225⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7272,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u1 Z92 1)⟩,⟨Z1019,(R (R Z4188 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1761,(R (R Z5103 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6754,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z296,Z3564,Z7746,Z296⟩,⟨(R u88 Z1233 88),Z4550,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z1905 109),Z5242,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),(R Z6873 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3729,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1388,Z4812,Z1388,Z1388⟩,⟨(R Z2078 u103 103),Z5455,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7080 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4012,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z4966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z5718,Z2253,Z2253⟩,⟨Z3012,Z7354,Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3080 124),(R (R Z7412 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z883,Z4086,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5011,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2284 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z147,Z3394,(R Z7521 u128 128),Z147⟩,⟨(R u93 Z1082 93),Z4234,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5133 u14 14) u78 78),Z1824,Z1824⟩,⟨Z2472,(R (R Z6784 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z350 u103 103),Z3614,Z7798,(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4733 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,Z5298,Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z550,Z3795,Z550,Z550⟩,⟨Z1416,Z4850,Z1416,Z1416⟩,⟨Z2171,Z5527,Z2171,Z2171⟩,⟨(R Z2839 u103 103),(R (R Z7191 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3121 29) 45),(R (R Z7442 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z941,(R (R Z4138 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1629 u16 16),(R (R Z5063 u14 14) u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2313 109),(R (R Z6297 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z184,Z3464,(R Z7587 u128 128),Z184⟩,⟨(R u88 Z1134 88),Z4326,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1845,(R (R Z5164 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u49 Z2505 49),Z6810,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3649,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1335,(R (R Z4758 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u39 Z1987 39),Z5357,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6963,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z574,Z3853,Z574,Z574⟩,⟨Z1447,(R (R Z4911 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2199,Z5599,Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z7238,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3259 u125 125) u128 128),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z65 65)⟩,⟨Z993,(R (R Z4163 u14 14) u78 78),Z993,Z993⟩,⟨Z1723,(R (R Z5087 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6539,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z247,Z3527,Z7706,Z247⟩,⟨(R u88 Z1177 88),Z4430,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1861,Z5217,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1362,Z4787,Z1362,Z1362⟩,⟨Z2041,Z5431,Z2041,Z2041⟩,⟨(R Z2731 u125 125),(R (R Z7038 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z607,Z3976,Z607,Z607⟩,⟨(R u29 Z1473 29),Z4937,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z5662,Z2237,Z2237⟩,⟨Z2982,(R (R Z7296 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u1 Z102 1)⟩,⟨Z1023,Z4196,Z1023,Z1023⟩,⟨(R u39 Z1770 39),(R (R Z5108 u14 14) u78 78),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2411 109),Z6758,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z300,Z3570,(R Z7753 u128 128),Z300⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4555,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1925,Z5249,Z1925,Z1925⟩,⟨(R u113 Z2557 113),(R Z6882 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3738,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1394,Z4817,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5463,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7089,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4024,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z4972,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2266 u60 60),Z5733,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3024 u60 60),(R Z7369 u128 128),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3087 124),(R (R Z7416 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z906,(R (R Z4122 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1581 93),Z5022,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2288 124),Z6075,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z160,Z3410,Z7532,Z160⟩,⟨Z1102,Z4258,Z1102,Z1102⟩,⟨Z1828,(R (R Z5141 u14 14) u78 78),Z1828,Z1828⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6788 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z354,Z3618,Z7808,Z354⟩,⟨Z1310,Z4738,Z1310,Z1310⟩,⟨Z1963,Z5314,Z1963,Z1963⟩,⟨(R u113 Z2614 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z557,Z3813,Z557,Z557⟩,⟨Z1424,Z4869,Z1424,Z1424⟩,⟨Z2178,Z5536,Z2178,Z2178⟩,⟨(R u120 Z2872 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7446 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z967,(R (R Z4143 u14 14) u78 78),Z967,Z967⟩,⟨(R u88 Z1637 88),(R (R Z5068 u14 14) u78 78),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2318 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z188,Z3489,Z7607,Z188⟩,⟨Z1140,Z4336,Z1140,Z1140⟩,⟨Z1849,(R (R Z5178 u14 14) u78 78),Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R Z6817 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3671,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1348,(R (R Z4763 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u39 Z1998 39),Z5368,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2668 124),(R Z6991 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z581,Z3861,Z581,Z581⟩,⟨(R u124 Z1452 124),(R (R Z4916 u14 14) u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2211,Z5608,Z2211,Z2211⟩,⟨(R Z2942 u125 125),Z7249,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,(R (R Z7464 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z4168 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1735,(R (R Z5091 u14 14) u78 78),Z1735,Z1735⟩,⟨Z2382,(R (R Z6716 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z270,Z3534,Z7734,Z270⟩,⟨(R u88 Z1184 88),Z4466,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1865,Z5226,Z1865,Z1865⟩,⟨(R u49 Z2528 49),Z6858,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z483,Z3715,Z483,Z483⟩,⟨Z1370,Z4793,Z1370,Z1370⟩,⟨(R Z2056 u56 56),Z5437,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2757 u56 56),(R (R Z7071 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z614 u80 80),Z3983,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1477 29),Z4941,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z5674,Z2241,Z2241⟩,⟨(R u124 Z2986 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R (R Z7484 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),Z4202,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1811,(R (R Z5115 u14 14) u78 78),Z1811,Z1811⟩,⟨(R u109 Z2424 109),(R Z6763 u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z314,Z3577,Z7771,Z314⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4568,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1936,Z5261,Z1936,Z1936⟩,⟨(R u49 Z2576 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,⟨Z1403,Z4826,Z1403,Z1403⟩,⟨(R u109 Z2122 109),Z5472,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2780 126),Z7130,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z768,(R (R Z4050 u14 14) u78 78),Z768,Z768⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4982,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2270,Z5746,Z2270,Z2270⟩,⟨(R u124 Z3030 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3094 124),(R (R Z7420 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4127 u14 14) u78 78),Z927,Z927⟩,⟨(R u93 Z1591 93),Z5042,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),Z6189,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z164,Z3422,(R Z7551 u128 128),Z164⟩,⟨(R Z1117 u24 24),Z4272,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R (R Z5148 u14 14) u78 78),Z1832,Z1832⟩,⟨(R u49 Z2491 49),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3633,(R Z7829 u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,Z4750,Z1322,Z1322⟩,⟨Z1971,Z5342,Z1971,Z1971⟩,⟨Z2626,(R (R Z6943 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z562,Z3823,Z562,Z562⟩,⟨(R Z1437 u60 60),Z4897,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2184,Z5546,Z2184,Z2184⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7199 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 (R Z3209 u125 125) 126),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z41 1)⟩,⟨Z983,(R (R Z4148 u14 14) u78 78),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5075 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3496,Z7618,Z192⟩,⟨Z1166,Z4370,Z1166,Z1166⟩,⟨Z1853,Z5197,Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3679,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z4771,Z1353,Z1353⟩,⟨(R u39 Z2003 39),Z5383,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2674 124),(R Z7008 u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z593,Z3880,Z593,Z593⟩,⟨(R u124 Z1458 124),Z4924,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2217,Z5624,Z2217,Z2217⟩,⟨(R (R Z2968 u60 60) u62 62),Z7258,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R (R Z7468 u16 16) u80 80),Z88⟩,⟨(R Z1010 u24 24),(R (R Z4172 u14 14) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1751,(R (R Z5096 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u45 Z2386 45),Z6743,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z286,Z3540,(R Z7740 u128 128),Z286⟩,⟨(R u88 Z1228 88),Z4520,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1869,Z5235,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6865,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z499,Z3721,Z499,Z499⟩,⟨Z1383,Z4801,Z1383,Z1383⟩,⟨(R u120 Z2072 120),Z5445,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2763 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3996,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z4953,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,Z5708,Z2246,Z2246⟩,⟨(R u126 Z2990 126),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z126 65)⟩,⟨Z1031,Z4216,Z1031,Z1031⟩,⟨Z1815,(R (R Z5120 u14 14) u78 78),Z1815,Z1815⟩,⟨Z2452,Z6772,Z2452,Z2452⟩⟩,⟨⟨Z329,Z3582,Z7776,Z329⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4599,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1945,Z5268,Z1945,Z1945⟩,⟨(R u49 Z2586 49),Z6908,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,Z3762,Z539,Z539⟩,⟨Z1408,Z4833,Z1408,Z1408⟩,⟨Z2144,Z5493,Z2144,Z2144⟩,⟨(R Z2809 u56 56),Z7152,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4056,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z4993,Z1553,Z1553⟩,⟨(R u124 Z2274 124),Z5782,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3034 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3044,(R (R Z7408 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4080,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5005,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2280 124),Z6033,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z139,Z3378,(R Z7500 u128 128),Z139⟩,⟨(R u29 Z1044 29),Z4230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R (R Z5129 u14 14) u78 78),Z1821,Z1821⟩,⟨(R Z2460 u16 16),(R (R Z6780 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z347,Z3595,(R Z7790 u128 128),Z347⟩,⟨(R u93 Z1286 93),Z4672,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,Z5279,Z1951,Z1951⟩,⟨(R u49 Z2591 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,Z3773,Z545,Z545⟩,⟨Z1413,Z4842,Z1413,Z1413⟩,⟨Z2157,Z5521,Z2157,Z2157⟩,⟨(R u120 Z2822 120),Z7182,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3102 124),(R (R Z7436 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4134 u14 14) u78 78),Z933,Z933⟩,⟨Z1606,(R (R Z5060 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u45 Z2308 45),(R (R Z6235 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z177,Z3460,Z7578,Z177⟩,⟨(R u88 Z1125 88),Z4310,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1837,(R (R Z5158 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2497 49),Z6801,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3642,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1329,(R (R Z4755 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u39 Z1978 39),Z5352,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2652 u60 60),Z6955,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z568,Z3845,Z568,Z568⟩,⟨Z1444,(R (R Z4908 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3235,(R (R Z7457 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z989,(R (R Z4155 u14 14) u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5081 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2334 45),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,Z7689,(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),Z4402,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1858,Z5212,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R Z6847 u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3686,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z4777,Z1358,Z1358⟩,⟨(R u39 Z2035 39),Z5419,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2714 113),Z7016,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z601,Z3885,Z601,Z601⟩,⟨(R u29 Z1470 29),Z4931,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5656,Z2230,Z2230⟩,⟨(R u124 Z2976 124),(R Z7277 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R (R Z7474 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z4190,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1762,(R (R Z5104 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6755,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3566,(R Z7747 u128 128),(R Z297 u78 78)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4551,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u109 Z1906 109),Z5246,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),Z6874,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3733,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1389,Z4813,Z1389,Z1389⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u120 Z2772 120),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z724,Z4014,Z724,Z724⟩,⟨(R u93 Z1496 93),Z4967,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2255,Z5719,Z2255,Z2255⟩,⟨Z3018,Z7356,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3081 124),(R (R Z7413 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z894,Z4087,Z894,Z894⟩,⟨(R u29 Z1568 29),Z5012,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2285 124),(R (R Z6043 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z148,Z3395,Z7522,Z148⟩,⟨(R u93 Z1083 93),Z4252,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,(R (R Z5137 u14 14) u78 78),Z1825,Z1825⟩,⟨(R Z2482 u128 128),(R (R Z6785 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z351 u103 103),Z3615,Z7799,(R Z351 u103 103)⟩,⟨(R u93 Z1299 93),Z4734,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1957,Z5302,Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z551,Z3799,Z551,Z551⟩,⟨Z1418,Z4852,Z1418,Z1418⟩,⟨Z2173,Z5531,Z2173,Z2173⟩,⟨(R u120 Z2867 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3124 29) 45),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z34 65)⟩,⟨Z957,(R (R Z4139 u14 14) u78 78),Z957,Z957⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5064 u14 14) u78 78),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3465,Z7590,Z185⟩,⟨(R u88 Z1135 88),Z4328,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1846,(R (R Z5172 u14 14) u78 78),Z1846,Z1846⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z386,Z3651,Z386,Z386⟩,⟨Z1341,(R (R Z4759 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u39 Z1989 39),Z5358,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2662 124),(R Z6970 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,⟨(R u124 Z1448 124),(R (R Z4912 u14 14) u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2205,Z5602,Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z7240,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3260 u125 125) u128 128),(R (R Z7461 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z997,(R (R Z4164 u14 14) u78 78),Z997,Z997⟩,⟨Z1729,(R (R Z5088 u14 14) u78 78),Z1729,Z1729⟩,⟨(R u109 Z2360 109),(R Z6625 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z250,Z3528,(R Z7711 u128 128),Z250⟩,⟨(R u88 Z1179 88),Z4434,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1862,Z5221,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z6855 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨Z1365,Z4789,Z1365,Z1365⟩,⟨Z2043,Z5432,Z2043,Z2043⟩,⟨Z2734,(R (R Z7053 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z611,(R (R Z3978 u14 14) u78 78),Z611,Z611⟩,⟨(R u29 Z1474 29),Z4938,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z5663,Z2238,Z2238⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R (R Z7479 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1024,Z4198,Z1024,Z1024⟩,⟨Z1789,(R (R Z5109 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u109 Z2412 109),Z6760,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z308,Z3572,Z7757,Z308⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4556,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1930,Z5253,Z1930,Z1930⟩,⟨(R u113 Z2558 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨Z1395,Z4819,Z1395,Z1395⟩,⟨(R u109 Z2115 109),Z5464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2776 120),Z7090,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4027,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z4973,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2267 u60 60),Z5737,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3026 124),Z7371,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3088 124),(R (R Z7417 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z907,(R (R Z4123 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1582 93),Z5023,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2290,(R (R Z6110 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z161,Z3413,Z7533,Z161⟩,⟨Z1113,Z4262,Z1113,Z1113⟩,⟨Z1829,(R (R Z5142 u14 14) u78 78),Z1829,Z1829⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6789 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z357,Z3619,(R Z7816 u128 128),Z357⟩,⟨Z1316,Z4741,Z1316,Z1316⟩,⟨Z1967,Z5320,Z1967,Z1967⟩,⟨(R u113 Z2615 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z559,Z3814,Z559,Z559⟩,⟨Z1425,Z4875,Z1425,Z1425⟩,⟨Z2180,Z5537,Z2180,Z2180⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7447 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z971,(R (R Z4144 u14 14) u78 78),Z971,Z971⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5072 u14 14) u78 78),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2319 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z189,Z3491,(R Z7611 u128 128),Z189⟩,⟨Z1146,Z4350,Z1146,Z1146⟩,⟨Z1850,(R (R Z5182 u14 14) u78 78),Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z6829,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3672,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1349,(R (R Z4767 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u39 Z1999 39),Z5373,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6993,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z585,Z3866,Z585,Z585⟩,⟨Z1453,(R (R Z4920 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨Z2946,Z7250,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7465 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4169 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1736,(R (R Z5092 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u45 Z2383 45),Z6720,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3536,Z7735,Z276⟩,⟨Z1190,Z4472,Z1190,Z1190⟩,⟨Z1866,Z5228,Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z6862 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z3716,Z488,Z488⟩,⟨Z1380,Z4794,Z1380,Z1380⟩,⟨(R u120 Z2068 120),Z5438,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7072 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z615,Z3984,Z615,Z615⟩,⟨(R u29 Z1483 29),Z4942,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,Z5675,Z2242,Z2242⟩,⟨(R u124 Z2987 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),Z4204,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1812 u103 103),(R (R Z5116 u14 14) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2433 u103 103),(R (R Z6764 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u39 Z316 39),Z3578,Z7773,(R u39 Z316 39)⟩,⟨(R u88 Z1244 88),Z4588,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1937,Z5262,Z1937,Z1937⟩,⟨(R u49 Z2577 49),Z6903,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3759,Z531,Z531⟩,⟨Z1405,Z4828,Z1405,Z1405⟩,⟨(R u109 Z2128 109),Z5474,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R Z7144 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4051 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z4990,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2271 124),Z5754,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3031 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3098 124),(R (R Z7421 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z929,(R (R Z4128 u14 14) u78 78),Z929,Z929⟩,⟨(R u93 Z1592 93),Z5046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2300 45),(R Z6229 u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z165,Z3427,Z7552,Z165⟩,⟨(R Z1118 u24 24),Z4274,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,(R (R Z5150 u14 14) u78 78),Z1833,Z1833⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3635,(R Z7831 u128 128),(R Z375 u16 16)⟩,⟨Z1323,(R (R Z4751 u14 14) u78 78),Z1323,Z1323⟩,⟨Z1973,Z5343,Z1973,Z1973⟩,⟨Z2628,(R (R Z6944 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z563,Z3830,Z563,Z563⟩,⟨Z1440,(R (R Z4904 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2185,Z5552,Z2185,Z2185⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3211,(R (R Z7453 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z984,(R (R Z4150 u14 14) u78 78),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5076 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6341 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z193,Z3498,(R Z7622 u128 128),Z193⟩,⟨Z1167,Z4378,Z1167,Z1167⟩,⟨Z1854,Z5202,Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z6839,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z429,Z3680,Z429,Z429⟩,⟨Z1354,Z4772,Z1354,Z1354⟩,⟨Z2030,Z5384,Z2030,Z2030⟩,⟨Z2681,Z7009,Z2681,Z2681⟩⟩,⟨⟨Z594,Z3881,Z594,Z594⟩,⟨(R u124 Z1459 124),Z4926,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2220,Z5638,Z2220,Z2220⟩,⟨(R (R Z2969 u60 60) u62 62),Z7259,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R (R Z7469 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),(R (R Z4185 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1755,(R (R Z5097 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z289,Z3542,Z7741,Z289⟩,⟨(R u88 Z1230 88),Z4527,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1870,Z5236,Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6867,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z500,Z3722,Z500,Z500⟩,⟨Z1384,Z4804,Z1384,Z1384⟩,⟨(R u120 Z2073 120),Z5447,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2764 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4006,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),Z4955,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z5710,Z2247,Z2247⟩,⟨(R u126 Z2991 126),Z7344,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,Z7490,(R u65 Z127 65)⟩,⟨(R u88 Z1032 88),Z4218,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1817 u103 103),(R (R Z5121 u14 14) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2456,Z6773,Z2456,Z2456⟩⟩,⟨⟨Z331,Z3589,Z7777,Z331⟩,⟨(R u88 Z1248 88),Z4619,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1946,Z5270,Z1946,Z1946⟩,⟨(R u49 Z2587 49),Z6909,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z541,Z3763,Z541,Z541⟩,⟨Z1409,Z4837,Z1409,Z1409⟩,⟨Z2150,Z5498,Z2150,Z2150⟩,⟨(R u120 Z2815 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,⟨(R u29 Z1554 29),Z4995,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z5801,Z2275,Z2275⟩,⟨(R u124 Z3035 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3045,(R (R Z7409 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4082,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2282 124),Z6035,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z141,Z3392,Z7516,Z141⟩,⟨(R u93 Z1070 93),Z4231,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5131 u14 14) u78 78),Z1822,Z1822⟩,⟨(R Z2461 u16 16),(R (R Z6782 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z348 u103 103),Z3596,(R Z7795 u128 128),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,Z5284,Z1953,Z1953⟩,⟨(R u113 Z2602 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z3793,Z546,Z546⟩,⟨Z1414,Z4844,Z1414,Z1414⟩,⟨Z2158,Z5523,Z2158,Z2158⟩,⟨Z2828,(R (R Z7188 u16 16) u80 80),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u124 Z3103 124) u128 128),(R (R Z7437 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z934,(R (R Z4135 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5061 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2310 45),Z6257,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z178,Z3462,Z7580,Z178⟩,⟨(R u88 Z1132 88),Z4314,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1838,(R (R Z5159 u14 14) u78 78),Z1838,Z1838⟩,⟨(R u49 Z2500 49),(R Z6805 u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z380,Z3644,Z380,Z380⟩,⟨Z1330,(R (R Z4756 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u39 Z1983 39),Z5353,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6957,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z569,Z3847,Z569,Z569⟩,⟨Z1445,(R (R Z4909 u14 14) u78 78),Z1445,Z1445⟩,⟨Z2197,Z5593,Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z7213,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,(R (R Z7458 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z991,(R (R Z4156 u14 14) u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5082 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2356 109),Z6533,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,Z7695,(R u65 Z232 65)⟩,⟨(R Z1173 u24 24),Z4422,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1859,Z5213,Z1859,Z1859⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z4785,Z1359,Z1359⟩,⟨(R u39 Z2037 39),Z5420,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2719 113),(R Z7021 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z605,Z3886,Z605,Z605⟩,⟨(R u29 Z1471 29),Z4932,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R u126 Z2978 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R (R Z7475 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),Z4192,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1763,(R (R Z5105 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u45 Z2398 45),Z6756,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3568,Z7748,(R Z298 u78 78)⟩,⟨(R u88 Z1235 88),Z4552,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z1920 u103 103),Z5247,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6877 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,Z3735,Z509,Z509⟩,⟨Z1391,Z4814,Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5458,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2773 120),Z7082,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4015,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4968,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2257,Z5724,Z2257,Z2257⟩,⟨(R Z3022 u60 60),Z7362,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3082 124),(R (R Z7414 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z901,Z4096,Z901,Z901⟩,⟨(R u29 Z1569 29),Z5016,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2286,Z6045,Z2286,Z2286⟩⟩,⟨⟨Z158,Z3397,Z7524,Z158⟩,⟨Z1091,Z4254,Z1091,Z1091⟩,⟨Z1826,(R (R Z5138 u14 14) u78 78),Z1826,Z1826⟩,⟨(R Z2483 u80 80),(R (R Z6786 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3616,(R Z7802 u128 128),(R Z352 u103 103)⟩,⟨Z1307,Z4735,Z1307,Z1307⟩,⟨Z1961,Z5306,Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z555,Z3800,Z555,Z555⟩,⟨Z1419,Z4854,Z1419,Z1419⟩,⟨Z2176,Z5533,Z2176,Z2176⟩,⟨(R u120 Z2869 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3202 126),(R (R Z7444 u16 16) u80 80),Z35⟩,⟨Z959,(R (R Z4140 u14 14) u78 78),Z959,Z959⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5066 u14 14) u78 78),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2315 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z186,Z3467,Z7600,Z186⟩,⟨(R u88 Z1137 88),Z4332,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R (R Z5173 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3654,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1344,(R (R Z4761 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u39 Z1993 39),Z5364,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6986,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z579,Z3856,Z579,Z579⟩,⟨(R u124 Z1449 124),(R (R Z4914 u14 14) u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7242,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3261 u125 125) u128 128),(R (R Z7462 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z998,(R (R Z4166 u14 14) u78 78),Z998,Z998⟩,⟨Z1733,(R (R Z5089 u14 14) u78 78),Z1733,Z1733⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6714,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z263,Z3530,(R Z7722 u128 128),Z263⟩,⟨(R u88 Z1180 88),Z4442,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1863,Z5223,Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6856,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3712,Z475,Z475⟩,⟨Z1368,Z4790,Z1368,Z1368⟩,⟨Z2045,Z5434,Z2045,Z2045⟩,⟨Z2744,(R (R Z7068 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3979 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1475 29),Z4939,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,Z5666,Z2239,Z2239⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R (R Z7481 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1025,Z4199,Z1025,Z1025⟩,⟨Z1799,(R (R Z5110 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u109 Z2420 109),Z6761,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u39 Z309 39),Z3574,Z7769,(R u39 Z309 39)⟩,⟨(R u88 Z1241 88),Z4562,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1931,Z5257,Z1931,Z1931⟩,⟨Z2574,Z6893,Z2574,Z2574⟩⟩,⟨⟨Z518,Z3741,Z518,Z518⟩,⟨Z1396,Z4821,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5467,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2777 126),Z7102,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z750,Z4028,Z750,Z750⟩,⟨(R u29 Z1505 29),Z4979,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2268 u60 60),Z5738,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3028 124),(R Z7376 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3092 124),(R (R Z7418 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z923,(R (R Z4124 u14 14) u78 78),Z923,Z923⟩,⟨(R u93 Z1583 93),Z5028,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2297 45),(R (R Z6111 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z162,Z3415,(R Z7538 u128 128),Z162⟩,⟨Z1114,Z4267,Z1114,Z1114⟩,⟨Z1830,(R (R Z5143 u14 14) u78 78),Z1830,Z1830⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6790 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z360,Z3620,Z7819,Z360⟩,⟨Z1318,Z4742,Z1318,Z1318⟩,⟨Z1968,Z5329,Z1968,Z1968⟩,⟨(R u113 Z2616 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z560,Z3816,Z560,Z560⟩,⟨Z1427,Z4884,Z1427,Z1427⟩,⟨Z2182,Z5541,Z2182,Z2182⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7197 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7449 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z979,(R (R Z4146 u14 14) u78 78),Z979,Z979⟩,⟨Z1659,(R (R Z5073 u14 14) u78 78),Z1659,Z1659⟩,⟨(R u109 Z2321 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z190,Z3493,Z7612,Z190⟩,⟨Z1148,Z4352,Z1148,Z1148⟩,⟨Z1851,(R (R Z5186 u14 14) u78 78),Z1851,Z1851⟩,⟨(R u113 Z2511 113),Z6830,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3675,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,Z4768,Z1350,Z1350⟩,⟨(R u39 Z2001 39),Z5376,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6994,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3868,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1454 124),Z4922,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2214,Z5618,Z2214,Z2214⟩,⟨Z2956,Z7251,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R (R Z7466 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1005,(R (R Z4170 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1749,(R (R Z5093 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6724,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z277,Z3538,Z7738,Z277⟩,⟨Z1193,Z4492,Z1193,Z1193⟩,⟨Z1867,Z5229,Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6863,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3718,Z489,Z489⟩,⟨Z1381,Z4798,Z1381,Z1381⟩,⟨(R u120 Z2070 120),Z5442,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7073 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z616 u80 80),Z3992,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),Z4947,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z5693,Z2243,Z2243⟩,⟨(R u124 Z2988 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R (R Z7486 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1029,Z4208,Z1029,Z1029⟩,⟨(R Z1813 u103 103),(R (R Z5117 u14 14) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,Z6769,Z2435,Z2435⟩⟩,⟨⟨(R u39 Z320 39),Z3579,Z7774,(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4595,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1940,Z5263,Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z6906,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z533,Z3760,Z533,Z533⟩,⟨Z1406,Z4829,Z1406,Z1406⟩,⟨Z2133,Z5476,Z2133,Z2133⟩,⟨(R u39 Z2806 39),Z7145,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4052 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4991,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2272,Z5760,Z2272,Z2272⟩,⟨(R u124 Z3032 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u124 Z3099 124) u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4130 u14 14) u78 78),Z930,Z930⟩,⟨(R u93 Z1593 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2301 45),(R Z6231 u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z166,Z3430,(R Z7556 u128 128),Z166⟩,⟨(R Z1119 u24 24),Z4275,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,(R (R Z5151 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u49 Z2493 49),Z6795,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3637,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1325,(R (R Z4752 u14 14) u78 78),Z1325,Z1325⟩,⟨Z1974,Z5345,Z1974,Z1974⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z564,Z3841,Z564,Z564⟩,⟨Z1441,(R (R Z4905 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2186,Z5558,Z2186,Z2186⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3216,(R (R Z7454 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z985,(R (R Z4151 u14 14) u78 78),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5077 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,(R (R Z6342 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z194,Z3500,Z7623,Z194⟩,⟨(R Z1169 u24 24),Z4380,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1855,Z5203,Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z6840,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z4773,Z1355,Z1355⟩,⟨(R u39 Z2031 39),Z5389,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2682 49),Z7011,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z595,Z3882,Z595,Z595⟩,⟨Z1460,Z4927,Z1460,Z1460⟩,⟨Z2223,Z5646,Z2223,Z2223⟩,⟨(R Z2970 u60 60),(R Z7264 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3323,(R (R Z7470 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1017,(R (R Z4186 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1759,(R (R Z5101 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u45 Z2394 45),Z6750,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3543,Z7742,(R Z294 u78 78)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4528,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5238,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2551 113),(R Z6868 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨Z1385,Z4806,Z1385,Z1385⟩,⟨(R u120 Z2075 120),Z5449,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z2768 126),(R (R Z7077 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4008,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z4957,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,Z5711,Z2249,Z2249⟩,⟨Z2999,Z7345,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z7494,(R u65 Z128 65)⟩,⟨(R u88 Z1033 88),Z4219,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1818,(R (R Z5122 u14 14) u78 78),Z1818,Z1818⟩,⟨(R Z2457 u16 16),Z6777,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z334,Z3591,(R Z7781 u128 128),Z334⟩,⟨Z1254,Z4620,Z1254,Z1254⟩,⟨Z1947,Z5271,Z1947,Z1947⟩,⟨(R u49 Z2588 49),Z6910,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z542,Z3764,Z542,Z542⟩,⟨Z1410,Z4838,Z1410,Z1410⟩,⟨Z2151,Z5510,Z2151,Z2151⟩,⟨(R u120 Z2817 120),Z7177,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4062,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z4997,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2276 124),Z5806,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3037,(R (R Z7405 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3051,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4084,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5007,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2283,(R (R Z6041 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z146,Z3393,Z7518,Z146⟩,⟨(R u93 Z1077 93),Z4232,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z5132 u14 14) u78 78),Z1823,Z1823⟩,⟨Z2466,(R (R Z6783 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z349 u103 103),Z3613,Z7797,(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),Z4706,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,Z5297,Z1954,Z1954⟩,⟨(R u113 Z2603 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z548,Z3794,Z548,Z548⟩,⟨Z1415,Z4849,Z1415,Z1415⟩,⟨Z2159,Z5526,Z2159,Z2159⟩,⟨Z2831,(R (R Z7189 u16 16) u80 80),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u124 Z3104 124) u128 128),(R (R Z7438 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z936,(R (R Z4136 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1628 u24 24),(R (R Z5062 u14 14) u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2312 45),(R Z6289 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3463,Z7582,Z181⟩,⟨(R u88 Z1133 88),Z4318,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1840,(R (R Z5160 u14 14) u78 78),Z1840,Z1840⟩,⟨(R u49 Z2502 49),Z6807,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3647,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1333,(R (R Z4757 u14 14) u78 78),Z1333,Z1333⟩,⟨(R u39 Z1984 39),Z5354,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6958 u128 128),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z573,Z3852,Z573,Z573⟩,⟨(R u124 Z1446 124),(R (R Z4910 u14 14) u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2198,Z5597,Z2198,Z2198⟩,⟨Z2916,(R Z7214 u128 128),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3258 u125 125) u128 128),(R (R Z7459 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z992,(R (R Z4162 u14 14) u78 78),Z992,Z992⟩,⟨Z1712,(R (R Z5083 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u109 Z2357 109),Z6535,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3512,Z7697,(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),Z4426,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1860,Z5215,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6849,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,⟨Z1360,Z4786,Z1360,Z1360⟩,⟨(R u39 Z2039 39),Z5424,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2720 113),(R Z7026 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,Z3889,Z606,Z606⟩,⟨(R u29 Z1472 29),Z4936,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,Z5658,Z2236,Z2236⟩,⟨(R u126 Z2979 126),(R (R Z7294 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R (R Z7477 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u88 Z1022 88),Z4194,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1765,(R (R Z5106 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u109 Z2409 109),Z6757,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3569,Z7750,(R Z299 u78 78)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4554,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1924,Z5248,Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R Z6880 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3737,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1392,Z4816,Z1392,Z1392⟩,⟨(R u45 Z2090 45),Z5459,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 (R u120 Z2774 120) 126),Z7084,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4016,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z4970,Z1500,Z1500⟩,⟨Z2260,Z5732,Z2260,Z2260⟩,⟨(R Z3023 u60 60),Z7364,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3086 124),(R (R Z7415 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z905,Z4100,Z905,Z905⟩,⟨(R u93 Z1580 93),Z5020,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 Z2287 124),Z6073,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z159,Z3399,Z7525,Z159⟩,⟨Z1095,Z4256,Z1095,Z1095⟩,⟨Z1827,(R (R Z5139 u14 14) u78 78),Z1827,Z1827⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6787 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z353,Z3617,Z7806,Z353⟩,⟨Z1309,Z4737,Z1309,Z1309⟩,⟨Z1962,Z5313,Z1962,Z1962⟩,⟨(R u113 Z2613 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z556,Z3811,Z556,Z556⟩,⟨Z1421,Z4859,Z1421,Z1421⟩,⟨Z2177,Z5535,Z2177,Z2177⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7194 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3203 126),(R (R Z7445 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z960,(R (R Z4142 u14 14) u78 78),Z960,Z960⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5067 u14 14) u78 78),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2317 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z187,Z3488,(R Z7604 u128 128),Z187⟩,⟨Z1138,Z4334,Z1138,Z1138⟩,⟨Z1848,(R (R Z5177 u14 14) u78 78),Z1848,Z1848⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3656,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1347,(R (R Z4762 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u39 Z1996 39),Z5366,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2666 120),Z6988,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z580,Z3857,Z580,Z580⟩,⟨Z1451,(R (R Z4915 u14 14) u78 78),Z1451,Z1451⟩,⟨Z2210,Z5607,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3263 u125 125),(R (R Z7463 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z999,(R (R Z4167 u14 14) u78 78),Z999,Z999⟩,⟨Z1734,(R (R Z5090 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6715,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3533,Z7733,(R Z269 u14 14)⟩,⟨(R u88 Z1181 88),Z4446,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1864,Z5224,Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z479,Z3713,Z479,Z479⟩,⟨Z1369,Z4792,Z1369,Z1369⟩,⟨Z2048,Z5436,Z2048,Z2048⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7069 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3980 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1476 29),Z4940,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,Z5673,Z2240,Z2240⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),Z4200,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1800,(R (R Z5114 u14 14) u78 78),Z1800,Z1800⟩,⟨(R u109 Z2421 109),Z6762,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3575,Z7770,(R u39 Z310 39)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4564,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1934,Z5259,Z1934,Z1934⟩,⟨Z2575,Z6901,Z2575,Z2575⟩⟩,⟨⟨Z519,Z3756,Z519,Z519⟩,⟨Z1400,Z4825,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5468,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2778 126),Z7124,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z767,Z4048,Z767,Z767⟩,⟨(R u93 Z1527 93),Z4980,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2269,Z5742,Z2269,Z2269⟩,⟨(R u124 Z3029 124),(R Z7382 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3093 124),(R (R Z7419 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z924,(R (R Z4126 u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1590 93),Z5041,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z163,Z3417,Z7546,Z163⟩,⟨(R Z1116 u24 24),Z4270,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R (R Z5147 u14 14) u78 78),Z1831,Z1831⟩,⟨(R u49 Z2490 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3632,Z7823,Z366⟩,⟨Z1321,Z4745,Z1321,Z1321⟩,⟨Z1969,Z5341,Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z561,Z3818,Z561,Z561⟩,⟨Z1430,Z4888,Z1430,Z1430⟩,⟨Z2183,Z5542,Z2183,Z2183⟩,⟨(R u120 Z2878 120),(R (R Z7198 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7451 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z980,(R (R Z4147 u14 14) u78 78),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5074 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2322 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z191,Z3495,(R Z7617 u128 128),Z191⟩,⟨Z1165,Z4366,Z1165,Z1165⟩,⟨Z1852,Z5196,Z1852,Z1852⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z406,Z3677,Z406,Z406⟩,⟨Z1352,Z4770,Z1352,Z1352⟩,⟨(R u39 Z2002 39),Z5377,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2673 120),Z7002,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z591 u16 16),Z3875,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1455 124),Z4923,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2215,Z5620,Z2215,Z2215⟩,⟨Z2966,Z7257,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z87,Z3318,(R (R (R Z7467 u16 16) u80 80) u128 128),Z87⟩,⟨Z1009,(R (R Z4171 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1750,(R (R Z5095 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u45 Z2385 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z285,Z3539,Z7739,Z285⟩,⟨Z1200,Z4516,Z1200,Z1200⟩,⟨Z1868,Z5230,Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z6864,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z3719,Z495,Z495⟩,⟨Z1382,Z4800,Z1382,Z1382⟩,⟨Z2071,Z5443,Z2071,Z2071⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7074 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z617 u80 80),Z3995,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),Z4951,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,Z5701,Z2244,Z2244⟩,⟨(R u126 Z2989 126),(R (R Z7305 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z125 65)⟩,⟨Z1030,Z4212,Z1030,Z1030⟩,⟨(R Z1814 u103 103),(R (R Z5118 u14 14) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2443,Z6771,Z2443,Z2443⟩⟩,⟨⟨Z328,Z3581,(R Z7775 u128 128),Z328⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4596,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1943,Z5267,Z1943,Z1943⟩,⟨(R u49 Z2579 49),Z6907,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z3761,Z536,Z536⟩,⟨Z1407,Z4831,Z1407,Z1407⟩,⟨Z2136,Z5480,Z2136,Z2136⟩,⟨(R u39 Z2807 39),Z7147,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z773 u80 80),Z4054,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4992,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2273,Z5773,Z2273,Z2273⟩,⟨(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u124 Z3100 124) u128 128),(R (R Z7434 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4131 u14 14) u78 78),Z931,Z931⟩,⟨(R u93 Z1594 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2305 45),(R (R Z6233 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z167,Z3432,Z7557,Z167⟩,⟨(R Z1121 u24 24),Z4286,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,(R (R Z5152 u14 14) u78 78),Z1835,Z1835⟩,⟨(R u49 Z2494 49),Z6799,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3639,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,(R (R Z4753 u14 14) u78 78),Z1327,Z1327⟩,⟨Z1975,Z5347,Z1975,Z1975⟩,⟨(R (R Z2650 u56 56) u60 60),Z6948,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z565,Z3842,Z565,Z565⟩,⟨Z1442,(R (R Z4906 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2187,Z5580,Z2187,Z2187⟩,⟨(R (R u120 Z2887 120) u128 128),Z7202,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3232,(R (R Z7455 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4152 u14 14) u78 78),Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5078 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,(R Z7626 u128 128),(R u1 Z195 1)⟩,⟨(R Z1170 u24 24),Z4382,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1856,Z5209,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6841,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3683,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z4774,Z1356,Z1356⟩,⟨(R u39 Z2032 39),Z5403,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2708 113),Z7012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z599,Z3883,Z599,Z599⟩,⟨(R u29 Z1468 29),Z4928,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z5653,Z2224,Z2224⟩,⟨(R (R Z2972 u60 60) u62 62),Z7266,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,(R (R Z7472 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1018,(R (R Z4187 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1760,(R (R Z5102 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u45 Z2395 45),Z6753,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3563,Z7743,(R Z295 u78 78)⟩,⟨(R u88 Z1232 88),Z4532,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z1880 45),Z5240,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3726,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1386,Z4808,Z1386,Z1386⟩,⟨(R u120 Z2076 120),Z5454,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z2769 126),(R (R Z7078 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4011,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z4965,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,Z5712,Z2251,Z2251⟩,⟨Z3011,Z7353,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z7495,(R u65 Z129 65)⟩,⟨(R u88 Z1034 88),Z4220,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1819,(R (R Z5126 u14 14) u78 78),Z1819,Z1819⟩,⟨(R Z2458 u16 16),(R Z6778 u128 128),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z340,Z3593,Z7784,Z340⟩,⟨(R u29 Z1255 29),Z4652,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5272,Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z6911,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,Z3765,Z543,Z543⟩,⟨Z1411,Z4839,Z1411,Z1411⟩,⟨Z2152,Z5512,Z2152,Z2152⟩,⟨(R u120 Z2818 120),Z7178,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4070,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5001,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2278 124),Z5842,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3041,(R (R Z7406 u16 16) u80 80),Z3041,Z3041⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35351 ok35351)
