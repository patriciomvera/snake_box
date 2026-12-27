import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s41223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577798329) (lf 129752774836260) (lf 57349)) (node (lf 88255274378863047984037892) (lf 107213659177000) (lf 140753326932004) (lf 88255274378863047984037892)) (node (lf 680003) (lf 1135030262339436640) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 7379481348182792060968) (lf 6376054815) (lf 6376054815))) (node (node (lf 13356032135) (lf 141304224686273) (lf 140754334285892) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 14228676692) (lf 9076861061328427384936) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 963865987433283630) (lf 128107668906181) (lf 128107668906181)) (node (lf 107598678076773038304034852) (lf 7822230230848925761582) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 96217938927759) (lf 3260711) (lf 7305586267904576503816) (lf 96217938927759)) (node (lf 1482805) (lf 963877533915988008) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 109962437656616) (lf 1728595) (lf 1728595)) (node (lf 62129722466349) (lf 1130504670667014152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3408225) (lf 9076861011850404134926) (lf 118209782145159)) (node (lf 12416622761) (lf 918834390481076278) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 116561923440716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153054011731837160) (lf 1071941932995690510) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1138823) (lf 1153056760108089528) (lf 1130522264866586662) (lf 1138823)) (node (lf 100617059360903) (lf 116561319952468) (lf 1153055656166457382) (lf 100617059360903)) (node (lf 125908377247941) (lf 12080775220) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556802136) (lf 8264961092519480180776) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 1044953871208480856) (lf 7379454313395251101828)) (node (lf 1433647) (lf 17046683715) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1135012668878323776) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 7822320306140008218676) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187983) (lf 3277113) (lf 8707691939896383438856) (lf 1187983)) (node (lf 1098979476296319124) (lf 900827139401121836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 123156845821996) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 1130537656016338952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164980977407000588) (lf 3178861) (lf 1153029266679037972) (lf 10478164980977407000588)) (node (lf 1400987) (lf 1008911876090257472) (lf 1400987) (lf 1400987)) (node (lf 14564368585) (lf 138553498501216) (lf 14564368585) (lf 14564368585)) (node (lf 13724904574675183108148) (lf 1130511268542185492) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 114852565098911132447113276) (lf 1130522266074546232) (lf 2483134469)) (node (lf 7046766631) (lf 13087522846) (lf 8707755023276515573828) (lf 7046766631)) (node (lf 127008023060679) (lf 1144000076923781148) (lf 127008023060679) (lf 127008023060679)) (node (lf 843843) (lf 6715398563727063498796) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3211535) (lf 1130537662458789992) (lf 42334217805837)) (node (lf 131404458746023) (lf 878296495940796446) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 94568469331996) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 8855392024062220468288) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465171) (lf 3260741) (lf 8781623031379431981064) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 878300895061114926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 105565196386356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194347) (lf 882790748511567884) (lf 16175194347) (lf 16175194347))) (node (node (lf 12819095703) (lf 3342709) (lf 7969885235038023893014) (lf 12819095703)) (node (lf 4362592303) (lf 963882476215304259) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 9371765730346996776988) (lf 1728715) (lf 1728715)) (node (lf 134705544077493) (lf 137998775910422) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764803079) (lf 9445881521099734106302) (lf 972885277557686299) (lf 4764803079)) (node (lf 128104447402121) (lf 12215148598) (lf 8707836089169320017990) (lf 128104447402121)) (node (lf 57729259970569) (lf 1080956279210246184) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 9371765739143089799212) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3490077) (lf 1130538762373087342) (lf 112710479093893)) (node (lf 7583834157) (lf 1135014319085289502) (lf 7583834157) (lf 7583834157)) (node (lf 1679561) (lf 98966650126366) (lf 1679561) (lf 1679561)) (node (lf 8855486620552901755048) (lf 85221278965768) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087519248516) (lf 3490125) (lf 1153030365653811212) (lf 954862087519248516)) (node (lf 1515577) (lf 1144009973803499566) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 138550679928886) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 698139315632504846) (lf 1974385) (lf 1974385))) (node (node (lf 123155906789520) (lf 3539325) (lf 1062950674377408548) (lf 123155906789520)) (node (lf 12819226783) (lf 1080980466318344259) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 9372026940224896368670) (lf 8389369885) (lf 8389369885)) (node (lf 16577650871) (lf 1130538756467507222) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 90119) (lf 17248985273) (lf 134150821412900) (lf 90119)) (node (lf 30239724216359) (lf 95668451541038) (lf 8560118003799113007142) (lf 30239724216359)) (node (lf 1728707) (lf 1135039055815114819) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 9371729708147047514152) (lf 1827031) (lf 1827031))) (node (node (lf 1188989884648439812) (lf 17248821441) (lf 1130531063107223622) (lf 1188989884648439812)) (node (lf 59926403964965) (lf 15033720928) (lf 1153056760375722092) (lf 59926403964965)) (node (lf 14564270217) (lf 900818891184865332) (lf 14564270217) (lf 14564270217)) (node (lf 16443613413) (lf 7896026214343152943150) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3195179) (lf 1044909887320260616) (lf 10671480971)) (node (lf 31339638464533) (lf 1134999476013858856) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 123156577386536) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091627) (lf 1130512367248523272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963870385950048390) (lf 3514795) (lf 6124994653782087483412) (lf 963870385950048390)) (node (lf 1007677) (lf 963870381587324982) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 138552156323916) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 140747018035214) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1204363) (lf 1040507) (lf 1130533259983028262) (lf 1204363)) (node (lf 6715398561535624495238) (lf 131951059927107) (lf 7969885253729721565240) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 13691387980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 7379562412976084877352) (lf 15101305049) (lf 15101305049))) (node (node (lf 1138699) (lf 3547567) (lf 1071975468972752984) (lf 1138699)) (node (lf 4228243495) (lf 878297595318222876) (lf 4228243495) (lf 4228243495)) (node (lf 12249124496039062568972) (lf 1080976070419546188) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577798375) (lf 9371846808334429126708) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187977) (lf 3506491) (lf 7969876220142187741192) (lf 1187977)) (node (lf 31339772796967) (lf 918841537910636588) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 98967723868206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8855504637150434525356) (lf 140747891343368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10537312397) (lf 3342701) (lf 1153051256911921172) (lf 10537312397)) (node (lf 4362575925) (lf 1135012667535679552) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 139654889193596) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 1130522263658627092) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630814725) (lf 1153060609606975724) (lf 1130533261190987832) (lf 4630814725)) (node (lf 3825541157) (lf 11543085091) (lf 8560262135479863541828) (lf 3825541157)) (node (lf 15503777927) (lf 954849992085504030) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 8855220876281263800364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136196747268) (lf 3424531) (lf 1071986464089030764) (lf 81000834017453136196747268)) (node (lf 1071952929991475342) (lf 878307491057238046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663119) (lf 105563585773596) (lf 1663119) (lf 1663119)) (node (lf 15638257865) (lf 8855392028460266979400) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645083369476) (lf 3211591) (lf 1153049057083326472) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 900815593925050414) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 972862741059141644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140077751713934) (lf 3277175) (lf 1153051257046138902) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1008918479804039244) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 9372080982320913285148) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 1130504671606538262) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617434119) (lf 17249067261) (lf 1044942876092203076) (lf 2617434119)) (node (lf 127554691580040) (lf 12886237248) (lf 1153049061244076102) (lf 127554691580040)) (node (lf 119310502125765) (lf 900814493138354220) (lf 119310502125765) (lf 119310502125765)) (node (lf 8929278100447367282850) (lf 8265006130714777223212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 3440927) (lf 140753864188020) (lf 7526974222789667537028)) (node (lf 1369155863667130408) (lf 774711505823563816) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1843401) (lf 112160789856286) (lf 1843401) (lf 1843401)) (node (lf 16040960235) (lf 1130480481410842632) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371463) (lf 3408215) (lf 1153055654421626892) (lf 47830836371463)) (node (lf 35737953542185) (lf 954862087988478004) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 116561118134336) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584194665) (lf 747682759824424974) (lf 7584194665) (lf 7584194665))) (node (node (lf 123158188490896) (lf 3441023) (lf 972885277557686308) (lf 123158188490896)) (node (lf 1581121) (lf 1144030862041055299) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 7084324435803647606824) (lf 14832804045) (lf 14832804045)) (node (lf 140204310323415) (lf 91269867290660) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 286739) (lf 17248887001) (lf 17181138980) (lf 286739)) (node (lf 88859811120682653817520134) (lf 100066498052150) (lf 1153029267886997542) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 1144046259834699888) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 7822230227550390878248) (lf 1826975) (lf 1826975))) (node (node (lf 1188989886728839172) (lf 3187075) (lf 1130534361642156102) (lf 1188989886728839172)) (node (lf 7315234829) (lf 16107462768) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 1144013271063314484) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 7896107279136445759534) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3309873) (lf 7305658325498614562824) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 783720904101576748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 95669054717996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307900154029) (lf 1130522262853320712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 237595) (lf 3309923) (lf 747678904554389524) (lf 237595)) (node (lf 94905178124558540946620442) (lf 1080971125167358006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549287205854937160) (lf 131955623329876) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16309182643) (lf 1130485979774369812) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597587) (lf 2056427) (lf 1130538757541249062) (lf 1597587)) (node (lf 8486322024707295297670) (lf 139647641436227) (lf 1153049060304551992) (lf 8486322024707295297670)) (node (lf 1630279) (lf 16107307120) (lf 1630279) (lf 1630279)) (node (lf 17248821465) (lf 8855337967672552390696) (lf 17248821465) (lf 17248821465))) (node (node (lf 11476787339) (lf 3227913) (lf 140751985139800) (lf 11476787339)) (node (lf 25841409253391) (lf 918841536836894748) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1135023663994601556) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 7896107283534492270646) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 1153029265873731592) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 963877534184423468) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 112161863598126) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 698139315498287116) (lf 1957999) (lf 1957999))) (node (node (lf 990878240020267148) (lf 3285391) (lf 1107967979624366102) (lf 990878240020267148)) (node (lf 4094074925) (lf 918844288233209928) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9371657643955939688476) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 1130533258775068692) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10000375941) (lf 2089087) (lf 1130537659237564472) (lf 10000375941)) (node (lf 57728185999397) (lf 11677319203) (lf 9076770969544670511172) (lf 57728185999397)) (node (lf 48933166964805) (lf 783718703803252776) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 7527082324569524437036) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3211543) (lf 1108015258624950299) (lf 95118293049483)) (node (lf 3154485289) (lf 918841536971112478) (lf 3154485289) (lf 3154485289)) (node (lf 1958111) (lf 117658213859356) (lf 1958111) (lf 1958111)) (node (lf 132506789388457) (lf 9298122893429356281928) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339626117) (lf 3342663) (lf 1153055654153191432) (lf 99516339626117)) (node (lf 105015642742935) (lf 918841538044854318) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 139650057355316) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718443) (lf 1062934733606715404) (lf 17114718443) (lf 17114718443))) (node (node (lf 12953313425) (lf 3187075) (lf 972868784883023908) (lf 12953313425)) (node (lf 8523341855) (lf 1135019269370642508) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 9371702681051725103134) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 972862741730230294) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 17249067249) (lf 1071964473856475204) (lf 10134560903)) (node (lf 1400875) (lf 13422362691) (lf 1153055658313941062) (lf 1400875)) (node (lf 15638012103) (lf 1080958478233501740) (lf 15638012103) (lf 15638012103)) (node (lf 7047258181) (lf 8855337969871575646252) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582788) (lf 3195173) (lf 7231754255613330292744) (lf 7527046286980976582788)) (node (lf 3691405331) (lf 878297596123529256) (lf 3691405331) (lf 3691405331)) (node (lf 1843345) (lf 131951999451166) (lf 1843345) (lf 1843345)) (node (lf 9224444023324234301610) (lf 1130484879457419272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044238822162438) (lf 3211609) (lf 1044913185855143950) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 963877534721294388) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 138551351017536) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194349) (lf 1130511268139532302) (lf 16175194349) (lf 16175194349))) (node (node (lf 417827) (lf 117660831105059) (lf 1044943972181000228) (lf 417827)) (node (lf 12953575609) (lf 1080981565829988419) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 7895981175048344272936) (lf 14832738461) (lf 14832738461)) (node (lf 17249001717) (lf 107762541953060) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1138821) (lf 1153056760913527000) (lf 882796796832153638) (lf 1138821)) (node (lf 127005338443943) (lf 112161125957708) (lf 1153040263003439142) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 10604380190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 9371756729744811786280) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111941) (lf 3260675) (lf 1130538759688732742) (lf 110512261111941)) (node (lf 15839109290) (lf 16912449603) (lf 15839109290) (lf 15839109290)) (node (lf 15772262603) (lf 900825488254632000) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7379517383576880857140) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956877) (lf 3408183) (lf 7231952413996934955016) (lf 9731956877)) (node (lf 134702322573461) (lf 810742495423397932) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 109962706092076) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091565) (lf 1130533257969762312) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302683) (lf 3228009) (lf 9076545763175022510100) (lf 1302683)) (node (lf 2056383) (lf 918841539252813888) (lf 2056383) (lf 2056383)) (node (lf 14564384981) (lf 131955757547606) (lf 14564384981) (lf 14564384981)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 1130511270958104632) (lf 1409359877)) (node (lf 22542605918217) (lf 13087506460) (lf 9076897063737167347768) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 783712106733486108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942181) (lf 8855392010868080934952) (lf 942181) (lf 942181))) (node (node (lf 42333143932939) (lf 3178765) (lf 1130533264412213352) (lf 42333143932939)) (node (lf 61026049777679) (lf 1135014318951071772) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 1135039057157390448) (lf 13758931085) (lf 13758931085)) (node (lf 9076870068535266164902) (lf 8855337980866691924032) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3547567) (lf 9002902895471056437256) (lf 12013723795)) (node (lf 65425170161703) (lf 1080971124496269356) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 131953073193006) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438291503) (lf 747682759690207244) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960965571011592206) (lf 3482023) (lf 1153012774138593302) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 1135017070347386952) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 9297933718055750565916) (lf 1827027) (lf 1827027)) (node (lf 16443416757) (lf 1130538756333289492) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 14093884496544365527102) (lf 140754334187576) (lf 1105927)) (node (lf 7046766601) (lf 12080930868) (lf 1153051260133146692) (lf 7046766601)) (node (lf 48933166964745) (lf 900812294115098664) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 9297969755648862617644) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 3375389) (lf 140754334613612) (lf 95118293082253)) (node (lf 7583686697) (lf 1080950779504255006) (lf 7583686697) (lf 7583686697)) (node (lf 13624729743) (lf 139648446742556) (lf 13624729743) (lf 13624729743)) (node (lf 16175145161) (lf 9298239993616737894484) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733704834072708) (lf 3375437) (lf 140746883891212) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1080959579020197934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 116560447045686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 1130537656284774412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15100780689) (lf 3416479) (lf 1107976775717404708) (lf 15100780689)) (node (lf 17114341567) (lf 963886874261880899) (lf 17114341567) (lf 17114341567)) (node (lf 8389369941) (lf 9371720695450234617886) (lf 8389369941) (lf 8389369941)) (node (lf 17114783959) (lf 1062934734277804054) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208351879) (lf 141304358772929) (lf 1107993270875504708) (lf 11208351879)) (node (lf 11611234443) (lf 13690830915) (lf 1153051261475323992) (lf 11611234443)) (node (lf 128106595147913) (lf 819750799357165614) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 8855446056262632734764) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879698046982) (lf 3326245) (lf 1152999579059339272) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 864783498371137576) (lf 16308936883) (lf 16308936883)) (node (lf 15101173905) (lf 95668786282536) (lf 15101173905) (lf 15101173905)) (node (lf 68726792478765) (lf 137997836386312) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145171) (lf 3391835) (lf 8560172033800502018062) (lf 118209782145171)) (node (lf 12953526455) (lf 1144013272338382900) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 117661166649416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347177) (lf 1130522263255973902) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29140078370853) (lf 107212853870620) (lf 1062968266563715108) (lf 29140078370853)) (node (lf 1597507) (lf 1144031961552699459) (lf 1597507) (lf 1597507)) (node (lf 6510338135) (lf 9371720700947792756776) (lf 6510338135) (lf 6510338135)) (node (lf 17249001705) (lf 118757658394660) (lf 17249001705) (lf 17249001705)))))) (node (node (node (node (node (lf 90117) (lf 16577667257) (lf 138004547862564) (lf 90117)) (node (lf 88255274414891845003001860) (lf 94568939913260) (lf 140753461166116) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 1135030264486920288) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 8264925063722461151272) (lf 8523603999) (lf 8523603999))) (node (node (lf 7305658333200028598407) (lf 141304224555201) (lf 972886381565771846) (lf 7305658333200028598407)) (node (lf 1417261) (lf 14362632278) (lf 9076870070726705397868) (lf 1417261)) (node (lf 119310502109321) (lf 1080959577745129518) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 8855247898978539700270) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 3309863) (lf 1153003977105915912) (lf 10671497359)) (node (lf 31339638579221) (lf 1008898686447255592) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 112161460944936) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 882790748243132424) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 819742003734659206) (lf 3440993) (lf 1153052356020912142) (lf 819742003734659206)) (node (lf 12953526441) (lf 918841538581725238) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 117661435084876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 1130534357884059662) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204359) (lf 1153055660596461752) (lf 1044926383417786406) (lf 1204359)) (node (lf 127005875364007) (lf 117657408553027) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 117111747289221) (lf 12214992950) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 8855256902879259574312) (lf 15101321433) (lf 15101321433))) (node (node (lf 900812293645844612) (lf 3449251) (lf 1130531064315183192) (lf 900812293645844612)) (node (lf 3154468903) (lf 17047249022) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1144019868133081152) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 7896107282434980642868) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940489) (lf 3359035) (lf 9002839845076273135624) (lf 9731940489)) (node (lf 134152566751380) (lf 918828887084204067) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726248130400632900) (lf 131952938975276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 1107970729612066824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10478164998020038606868) (lf 3195245) (lf 1153030366190682132) (lf 10478164998020038606868)) (node (lf 2056363) (lf 1008913531800387648) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638600) (lf 139653010145376) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724936101521842143284) (lf 891797948303196180) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630618117) (lf 141304224719085) (lf 1044936279022436408) (lf 4630618117)) (node (lf 31338833174537) (lf 11275624488) (lf 9002902928456405270596) (lf 31338833174537)) (node (lf 118210990497927) (lf 810734804009386014) (lf 118210990497927) (lf 118210990497927)) (node (lf 843811) (lf 7527055302971760164908) (lf 843811) (lf 843811))) (node (node (lf 9887652997285959254020) (lf 3244303) (lf 1108013062084804712) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 878297595452440606) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 95667980976156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960348811304) (lf 8855446067257749012544) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 46731190509587) (lf 3293509) (lf 9002983960264349253640) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 819750800632234030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 109963242962996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192090799) (lf 1130511268005314572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579351) (lf 3162487) (lf 1153030366324899862) (lf 14966579351)) (node (lf 4362592287) (lf 963882483530252364) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 8855337961075482624028) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 747682760361295894) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543626759) (lf 9445881521099733975230) (lf 972885282054144068) (lf 1543626759)) (node (lf 128105521160329) (lf 12214362166) (lf 9002983994349209714758) (lf 128105521160329)) (node (lf 57730333745161) (lf 1144006673993547816) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 7379562415175108132908) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3522845) (lf 140753461534830) (lf 112711552835717)) (node (lf 7583834153) (lf 1144003926154002462) (lf 7583834153) (lf 7583834153)) (node (lf 1843405) (lf 100066161770526) (lf 1843405) (lf 1843405)) (node (lf 7449976939) (lf 138003205521435) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3391829) (lf 1153040261258608652) (lf 1237015)) (node (lf 35737953558581) (lf 819754099167117364) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 139650191573046) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946281) (lf 698140415144149006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 123158188507292) (lf 3359103) (lf 1107986671322202148) (lf 123158188507292)) (node (lf 17114325167) (lf 1080980471888609364) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 9372080983420424912926) (lf 15101305045) (lf 15101305045)) (node (lf 140204310421719) (lf 140747891458070) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 155655) (lf 16443580633) (lf 138005084799012) (lf 155655)) (node (lf 88858040197222780681601030) (lf 95667175841838) (lf 9002839861568947552294) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 1135039060579942512) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 6715425583125804515368) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152082650513412) (lf 141303419248833) (lf 1062958374113345606) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 15033172035) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012041) (lf 1008905282241953844) (lf 15638012041) (lf 15638012041)) (node (lf 15906676933) (lf 7379562416274619760686) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3178801) (lf 1062924286098178056) (lf 11745222795)) (node (lf 64325255864357) (lf 1135014319756378152) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 131952670539816) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873069) (lf 972852292208517128) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419851398) (lf 3539297) (lf 6789077440436839301140) (lf 963870386419851398)) (node (lf 516123) (lf 1008906383028650038) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 139651667968076) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 140747891392526) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 2072827) (lf 1071947981182058534) (lf 1335435)) (node (lf 8486322024707362447522) (lf 131954482741360) (lf 1153030368606601272) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 14228258900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843421) (lf 7822320299542938452008) (lf 1843421) (lf 1843421))) (node (node (lf 1006739467) (lf 3383707) (lf 1130534362850115672) (lf 1006739467)) (node (lf 3154436111) (lf 878300893853155356) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939107644646129676) (lf 1135019265948090444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257863) (lf 8855392017465150701620) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3522875) (lf 8560172030501967134728) (lf 1543675923)) (node (lf 31339772796951) (lf 954857684640227372) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530389) (lf 100067235512366) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368015970476) (lf 140746616168456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14832345237) (lf 3162479) (lf 1153055654958497812) (lf 14832345237)) (node (lf 4362575917) (lf 1135014321366990912) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 6420178592157042720796) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 1044920335634071572) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9463472261) (lf 1153060609606975708) (lf 1071957876786708536) (lf 9463472261)) (node (lf 2751766537) (lf 11544059948) (lf 8707836088069808390212) (lf 2751766537)) (node (lf 127008023044231) (lf 1134993977180651550) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892581) (lf 6715425585324827770924) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121271134789636) (lf 3195157) (lf 1130534364192292972) (lf 9887797121271134789636)) (node (lf 1071961176664260750) (lf 900827138461597726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827015) (lf 109961632350236) (lf 1827015) (lf 1827015)) (node (lf 15638257833) (lf 9298113886230101524552) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516339626131) (lf 3227975) (lf 9076861008551869251592) (lf 99516339626131)) (node (lf 135802102669463) (lf 900815587818102830) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 123157382692916) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114734831) (lf 1130522263121756172) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671595665) (lf 3309943) (lf 1153052356557783062) (lf 10671595665)) (node (lf 8523341879) (lf 1080976073842098252) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 6346436652957855711262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086116386390102) (lf 882790749182656534) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764917767) (lf 141304359002353) (lf 1130531062973005892) (lf 4764917767)) (node (lf 1044936279962468488) (lf 12885450816) (lf 9076861042636729712710) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 918828891647868972) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 7527172396562072010796) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3490079) (lf 140754334679156) (lf 7527046280383705464964)) (node (lf 1369155863667114024) (lf 878296496611885096) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1974473) (lf 116558836432926) (lf 1974473) (lf 1974473)) (node (lf 15906726091) (lf 698136016694919176) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 3424599) (lf 6789068429939049660430) (lf 47832447049751)) (node (lf 1405154423445291048) (lf 954862082686738484) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 135804250415255) (lf 117660629778496) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792662171752) (lf 1130494775464869902) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 303139) (lf 3506559) (lf 1044942872669356068) (lf 303139)) (node (lf 4362592313) (lf 1144030866671910996) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 7379472340983537303592) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323383) (lf 137999849668644) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 548883) (lf 17248886969) (lf 17181925412) (lf 548883)) (node (lf 88859811120685952352403462) (lf 105562780491840) (lf 7969885243834116915238) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 1144052854756982908) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587295) (lf 8264952085320225423400) (lf 17114587295) (lf 17114587295))) (node (node (lf 92918464454791) (lf 3195139) (lf 1098987171132375110) (lf 92918464454791)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 864791193677463606) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 8855337970971087274030) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3195187) (lf 7969741112153366380552) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 783720897659125804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 98967589650476) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 1044920334828765192) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 253979) (lf 3457381) (lf 140747420762132) (lf 253979)) (node (lf 1564851) (lf 1135014320695902262) (lf 1564851) (lf 1564851)) (node (lf 1549291054346960968) (lf 138552693194836) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9224480056519836713138) (lf 85222083559444) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7158066364012550996100) (lf 2072701) (lf 140748629696550) (lf 7158066364012550996100)) (node (lf 1384489) (lf 139651064135806) (lf 9076861034940148318264) (lf 1384489)) (node (lf 56630687899719) (lf 16912613500) (lf 56630687899719) (lf 56630687899719)) (node (lf 2105569) (lf 9298059825442386935848) (lf 2105569) (lf 2105569))) (node (node (lf 13624270987) (lf 3260681) (lf 140751984877656) (lf 13624270987)) (node (lf 61026049810471) (lf 954870333855924252) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 1144030863249358932) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 8855337975369133785142) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 3440961) (lf 7969885227341442498568) (lf 10134659219)) (node (lf 65424767508519) (lf 1008900885470511148) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 116559910174766) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574827) (lf 698140415009931276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302559) (lf 3309935) (lf 140747554979862) (lf 1302559)) (node (lf 4094074909) (lf 954873085252239432) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 6346436651858344083484) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 1071941933398343700) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221601413) (lf 14093884496544902529118) (lf 1107986673805738040) (lf 13221601413)) (node (lf 57727112224777) (lf 11678277678) (lf 1153040265016705092) (lf 57727112224777)) (node (lf 57729259987013) (lf 810740301567524904) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 7822230229749414133804) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3277079) (lf 1108015261108060268) (lf 112710479093899)) (node (lf 4362461229) (lf 963857187447791646) (lf 4362461229) (lf 4362461229)) (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 15638241481) (lf 9371909869724328706120) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670533) (lf 3457353) (lf 1152999579327774732) (lf 117108525670533)) (node (lf 135801968320663) (lf 954870335063883822) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 105565330604086) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773485231) (lf 1130533258238197772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15100797073) (lf 3219847) (lf 1044926379994693668) (lf 15100797073)) (node (lf 12953575607) (lf 1144026466477916236) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 6420241643651337650206) (lf 8389402717) (lf 8389402717)) (node (lf 16577880279) (lf 1130522263792844822) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208302727) (lf 17249067233) (lf 1130534361507938372) (lf 11208302727)) (node (lf 3154485291) (lf 13423370312) (lf 1153049062452035672) (lf 3154485291)) (node (lf 13490512009) (lf 1135001673762045996) (lf 13490512009) (lf 13490512009)) (node (lf 7047258149) (lf 7896125292435443646508) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3227941) (lf 7305541231908302716936) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 810740302842593320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1974417) (lf 138549069316126) (lf 1974417) (lf 1974417)) (node (lf 1941613) (lf 698140414741495816) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044239291965446) (lf 3277145) (lf 140747018108942) (lf 10256777044239291965446)) (node (lf 101717107974313) (lf 1008913530995081268) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 139650862661696) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363561) (lf 891797947900542990) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1368227) (lf 1335440) (lf 1098987168514752548) (lf 1368227)) (node (lf 17248559295) (lf 1080981571400237142) (lf 17248559295) (lf 17248559295)) (node (lf 16980353181) (lf 8264916056523206393896) (lf 16980353181) (lf 16980353181)) (node (lf 16577896681) (lf 138001863180324) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1204357) (lf 1153056760913526968) (lf 891803996086911014) (lf 1204357)) (node (lf 100616656707719) (lf 112159850332227) (lf 9076861025044543668262) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 11275468840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 7084369471799921393704) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 3285391) (lf 140750777180230) (lf 110512261177481)) (node (lf 129753983303820) (lf 16913031292) (lf 129753983303820) (lf 129753983303820)) (node (lf 13758980235) (lf 918839886764146752) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 7896026217641687826484) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956877) (lf 3424567) (lf 7305739390291907379208) (lf 9731956877)) (node (lf 134702591025301) (lf 878300894926897196) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 112161729380396) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057627309) (lf 1071941932593037320) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 3260777) (lf 1153012774004375572) (lf 1269907)) (node (lf 1466539) (lf 954868679756505152) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 138552827412566) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798484) (lf 828747553519894548) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483101701) (lf 14020088513050675347516) (lf 891813891691561016) (lf 2483101701)) (node (lf 57727112241189) (lf 10603487262) (lf 1153055657374416952) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 1008892088102420508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 8855401018067335692328) (lf 827459) (lf 827459))) (node (node (lf 24740957888517) (lf 3195149) (lf 1071984265065775208) (lf 24740957888517)) (node (lf 96218744414351) (lf 1144003926019784732) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 1144052853481914492) (lf 15906611405) (lf 15906611405)) (node (lf 1908841) (lf 7822338327135587500096) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3178821) (lf 1153030365385375752) (lf 14161207443)) (node (lf 65424633159703) (lf 1135014320024813612) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 138550143057966) (lf 134704470204565) (lf 134704470204565)) (node (lf 13503521126143666995246) (lf 1130494775330652172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10551960982613777399830) (lf 3178869) (lf 1153022669743390742) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 1144024269602144328) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 7895990175650529263644) (lf 1827019) (lf 1827019)) (node (lf 139104664461525) (lf 140747891441684) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 891820483057057819) (lf 1006706695)) (node (lf 57728185999369) (lf 12080144436) (lf 1153052359644790852) (lf 57728185999369)) (node (lf 57729259986953) (lf 954855489643642920) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 9371756731943835041836) (lf 1892515) (lf 1892515))) (node (node (lf 112710479126669) (lf 3391773) (lf 1099009161364930670) (lf 112710479126669)) (node (lf 7583834159) (lf 1080971123556745246) (lf 7583834159) (lf 7583834159)) (node (lf 14966907023) (lf 92369580261406) (lf 14966907023) (lf 14966907023)) (node (lf 16175145129) (lf 9372081013107238862932) (lf 16175145129) (lf 16175145129))) (node (node (lf 954848892909928580) (lf 3391821) (lf 1153012773467504652) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1080971124630487086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 117659958689846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16040911023) (lf 1107970729880502284) (lf 16040911023) (lf 16040911023))) (node (node (lf 15101075613) (lf 3441021) (lf 140748628738084) (lf 15101075613)) (node (lf 12819292335) (lf 963886881576763476) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 7379508364282998194206) (lf 6241820701) (lf 6241820701)) (node (lf 17114783927) (lf 1130533258909286422) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355835527) (lf 17249050865) (lf 140750642249755) (lf 13355835527)) (node (lf 15772000427) (lf 13691805772) (lf 1153052360986968152) (lf 15772000427)) (node (lf 14564270277) (lf 864786795630952494) (lf 14564270277) (lf 14564270277)) (node (lf 7852564549) (lf 9298167914032467279916) (lf 7852564549) (lf 7852564549))) (node (node (lf 1215997189164187654) (lf 3162407) (lf 7969660047360073564168) (lf 1215997189164187654)) (node (lf 12282388627) (lf 900812295390167080) (lf 12282388627) (lf 12282388627)) (node (lf 16174915729) (lf 98967321215016) (lf 16174915729) (lf 16174915729)) (node (lf 68727060930661) (lf 747682759421771784) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 100615985488007) (lf 3490139) (lf 1153029266276384782) (lf 100615985488007)) (node (lf 12416639145) (lf 1144021519816441908) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 131954818023496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177961) (lf 1044920335231418382) (lf 16175177961) (lf 16175177961))) (node (node (lf 55528894275589) (lf 86871082819614) (lf 140751984590884) (lf 55528894275589)) (node (lf 565315) (lf 1144031966183538774) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 6641611585233067819048) (lf 8523620447) (lf 8523620447)) (node (lf 17249001689) (lf 138003205521444) (lf 17249001689) (lf 17249001689)))))) (node (node (node (node (node (lf 155653) (lf 17248985321) (lf 130852286480420) (lf 155653)) (node (lf 88255274414894044026257412) (lf 94567664214060) (lf 140753863868452) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1144037459110920259) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 8855220874082240544808) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 17248952545) (lf 1130522267014070342) (lf 1122313)) (node (lf 3020251173) (lf 14362001475) (lf 9076897092324469669996) (lf 3020251173)) (node (lf 128106595131529) (lf 819754097892048948) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 7084369475098456277038) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745239183) (lf 3326247) (lf 828737101985251336) (lf 11745239183)) (node (lf 64325255864371) (lf 1080956280485314600) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933395) (lf 116559507521576) (lf 5704933395) (lf 5704933395)) (node (lf 68726792233005) (lf 1130511267736879112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 3473761) (lf 1153055654555844622) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 954863182198366262) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 123158993305676) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 1098963530759962638) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 2056315) (lf 1130531060959739942) (lf 1335431)) (node (lf 127005338427527) (lf 123158389719136) (lf 7969876246530466807864) (lf 127005338427527)) (node (lf 125908377182341) (lf 12886081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843423) (lf 9297978760649094119464) (lf 1843423) (lf 1843423))) (node (node (lf 900812294115631238) (lf 3482023) (lf 1062968269717995608) (lf 900812294115631238)) (node (lf 3154468879) (lf 711654507528044572) (lf 3154468879) (lf 3154468879)) (node (lf 59928551661581) (lf 963880281084444744) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8855337974269622157364) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 3391803) (lf 1153022668803866632) (lf 9731940489)) (node (lf 134152768102548) (lf 918828892922937388) (lf 134152768102548) (lf 134152768102548)) (node (lf 102762089264516544363790356) (lf 138550008840236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368016167116) (lf 1130538755527983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10478164998020038606860) (lf 3244397) (lf 1153040261795479572) (lf 10478164998020038606860)) (node (lf 2056347) (lf 1080969474624847936) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 138554572243056) (lf 778333) (lf 778333)) (node (lf 16980549875) (lf 1130512368053829652) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483200005) (lf 139104664527069) (lf 1130531062167699512) (lf 2483200005)) (node (lf 57728185999399) (lf 11274838056) (lf 9076689904751377694788) (lf 57728185999399)) (node (lf 15503909063) (lf 864777999537930270) (lf 15503909063) (lf 15503909063)) (node (lf 942187) (lf 7822203208151649861676) (lf 942187) (lf 942187))) (node (node (lf 9887797112474035109892) (lf 3293455) (lf 1130538761970434152) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 819744752982736926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663175) (lf 98966515908636) (lf 1663175) (lf 1663175)) (node (lf 13282160193960214593576) (lf 8855355999663247949896) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46732801187861) (lf 3342661) (lf 9076770936559321677832) (lf 46732801187861)) (node (lf 105015777091751) (lf 864786796906020910) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 112162266251316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 891797947766325260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12819095695) (lf 3211639) (lf 1153040261929697302) (lf 12819095695)) (node (lf 8523358271) (lf 1008918477656555596) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 7822338307344378200092) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1130494776001740822) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 9445881521099197104318) (lf 1130522266879852612) (lf 2617368583)) (node (lf 101166412513416) (lf 13087719478) (lf 9076770970644182138950) (lf 101166412513416)) (node (lf 12101532535098123534404) (lf 783720902826508332) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1990819) (lf 7527136367765052981292) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3359007) (lf 140754334629998) (lf 112711552966797)) (node (lf 1369129474180087848) (lf 1144001175226966046) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1974477) (lf 105563719991326) (lf 1974477) (lf 1974477)) (node (lf 7315742795) (lf 17181925403) (lf 7315742795) (lf 7315742795))) (node (node (lf 30238650327059) (lf 3424597) (lf 9076861010750892507148) (lf 30238650327059)) (node (lf 31339772813353) (lf 900818892459933748) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 109964048269376) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584211053) (lf 85221680906254) (lf 7584211053) (lf 7584211053))) (node (node (lf 1008911880251736208) (lf 3383707) (lf 140749836845092) (lf 1008911880251736208)) (node (lf 17114325151) (lf 1135023662652096579) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 6420241649148895789096) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 140747555692566) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 548871) (lf 16443580601) (lf 135250333057060) (lf 548871)) (node (lf 88859811120685952419553314) (lf 107214061830190) (lf 9076626837863919976486) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 1144046257687216240) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 7084360464600666636328) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152082650513412) (lf 9482770506746634698944) (lf 1130533262130511942) (lf 9740205152082650513412)) (node (lf 3020201997) (lf 15033983072) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906121) (lf 1080962876280012852) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 9371810776238875213870) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3211569) (lf 140746615455752) (lf 96217938911367)) (node (lf 64325255864341) (lf 1144006675268616232) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 138549740404776) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639757) (lf 972862740790706184) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7896026205551422750854) (lf 3162467) (lf 9002686729286012026900) (lf 7896026205551422750854)) (node (lf 1007679) (lf 1008913531129298998) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 117661971955796) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880275) (lf 140754333843470) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 2089211) (lf 1130537658029604902) (lf 1597579)) (node (lf 8486285992611741450374) (lf 138549405024380) (lf 8707836081472738623544) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 14362476630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821465) (lf 7896107275837910876200) (lf 17248821465) (lf 17248821465))) (node (node (lf 9597722763) (lf 3178761) (lf 1130537661385048152) (lf 9597722763)) (node (lf 7449468967) (lf 900827138327379996) (lf 7449468967) (lf 7449468967)) (node (lf 12249124504285601103884) (lf 963886878154211412) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257831) (lf 9298113875234985246772) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3350935) (lf 8707745983091911983112) (lf 3422740499)) (node (lf 65424767508531) (lf 954870334929666092) (lf 65424767508531) (lf 65424767508531)) (node (lf 117112149942421) (lf 105564793733166) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298226494919463764140) (lf 140754333794312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832345229) (lf 3211631) (lf 747680004066017302) (lf 14832345229)) (node (lf 4362575901) (lf 1144019866924638272) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 8264852999531353325596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134706483601589) (lf 1130531059751780372) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10000343173) (lf 1153060609606910172) (lf 1130534360702631992) (lf 10000343173)) (node (lf 7046766629) (lf 11543273516) (lf 8781623064364780814404) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1144001176435408926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 7084360466799689891884) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720907) (lf 3277077) (lf 1099008061853302892) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 918823944785068062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958087) (lf 112160655638556) (lf 1958087) (lf 1958087)) (node (lf 128108608430249) (lf 8265105225299742343240) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 3260743) (lf 1153051256106614792) (lf 117108525670547)) (node (lf 100617327796375) (lf 918829986595848227) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 131953475846196) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 1044920335097200652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12953313437) (lf 3342711) (lf 1153055655092715542) (lf 12953313437)) (node (lf 4228243487) (lf 1135019267223158860) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 6641584558137745408030) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386390070) (lf 1130511268676403222) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4765048839) (lf 141304359002337) (lf 1062957274601717828) (lf 4765048839)) (node (lf 1044936279962468488) (lf 13087801408) (lf 1153051260267364422) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 954857688666898476) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 7822320301741961707564) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582794) (lf 3522847) (lf 140753998405750) (lf 7527046286980976582794)) (node (lf 1466419) (lf 783718705078321192) (lf 1466419) (lf 1466419)) (node (lf 1646737) (lf 117658348077086) (lf 1646737) (lf 1646737)) (node (lf 15906726059) (lf 1130481580922486792) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632915856606773254) (lf 3490135) (lf 1153003977508569102) (lf 10256632915856606773254)) (node (lf 1405158271937331240) (lf 954870335466537012) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 135804116164807) (lf 123158187999296) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107241) (lf 1130504671069667342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 3539327) (lf 140750642249764) (lf 319523)) (node (lf 4362575929) (lf 1008923970718318659) (lf 4362575929) (lf 4362575929)) (node (lf 14832803997) (lf 7527046293573482151976) (lf 14832803997) (lf 14832803997)) (node (lf 140204310192311) (lf 101165472088100) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248755897) (lf 828753601303609382) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 109960827043875) (lf 1153030367398641702) (lf 100617059377319)) (node (lf 55530505150469) (lf 1144052856904466556) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 8855247895680004816936) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111943) (lf 3219847) (lf 1130537660177088582) (lf 110512261111943)) (node (lf 130303739125901) (lf 16107724912) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328511995280900106) (lf 900819990696493110) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986815079) (lf 7896125293534955274286) (lf 7986815079) (lf 7986815079))) (node (node (lf 6420178585566483398790) (lf 3424565) (lf 8560036922513145774088) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 878297596391964716) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 100067101294636) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057823917) (lf 1130531058946473992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 221195) (lf 3178857) (lf 6789149498030877360148) (lf 221195)) (node (lf 1564843) (lf 1144014371850010678) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 139652204838996) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 137998641692692) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 68727329366109) (lf 140754334040102) (lf 1089541)) (node (lf 2751782949) (lf 10940022812) (lf 1153051259327840312) (lf 2751782949)) (node (lf 12027736550504451858498) (lf 17046831230) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 843877) (lf 9371846801737359360040) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 140754334449752) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 963877533110681628) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 1080987065535823968) (lf 14832738501) (lf 14832738501)) (node (lf 16577781927) (lf 9371909859828724056118) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3506497) (lf 8560181037701221892104) (lf 12013707411)) (node (lf 65424767508503) (lf 1008913530458210348) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 117659421818926) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574823) (lf 85221546688524) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 34636696838159) (lf 3342703) (lf 6789149499130388987926) (lf 34636696838159)) (node (lf 8389107765) (lf 963880282359513160) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 8855193845887406506012) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1130537656821645332) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221666949) (lf 14093884496544902529086) (lf 1130538758749208632) (lf 13221666949)) (node (lf 3825541129) (lf 11677491246) (lf 1153049061109858372) (lf 3825541129)) (node (lf 40136939708425) (lf 819747500822282280) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 8264952087519248678956) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3293463) (lf 1108015258960576620) (lf 112711552835723)) (node (lf 7583686701) (lf 963877533244899358) (lf 7583686701) (lf 7583686701)) (node (lf 1958031) (lf 131951865233436) (lf 1958031) (lf 1958031)) (node (lf 15638241449) (lf 8855446073854818779212) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136348821) (lf 3162443) (lf 1153002877862707212) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 963865983540813870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 109963377180726) (lf 65427317907527) (lf 65427317907527)) (node (lf 16040943791) (lf 1071941932861472780) (lf 16040943791) (lf 16040943791))) (node (node (lf 15101075615) (lf 3375485) (lf 1071947978161569828) (lf 15101075615)) (node (lf 12953575599) (lf 1144026463994478659) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 7527046288075924013086) (lf 6510321693) (lf 6510321693)) (node (lf 16577880247) (lf 1044920335768289302) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 17249067201) (lf 1098986071620747332) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 13690830883) (lf 9003074076237361938520) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 1144008873016803372) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 8265060173910305767468) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750411) (lf 3260709) (lf 1152998479547695112) (lf 25840603750411)) (node (lf 12282405043) (lf 819747494782369827) (lf 12282405043) (lf 12282405043)) (node (lf 16174915785) (lf 139648580960286) (lf 16174915785) (lf 16174915785)) (node (lf 68727060930667) (lf 1130485978969063432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985488019) (lf 3293529) (lf 1153012773601722382) (lf 100615985488019)) (node (lf 12416639157) (lf 1080971125033140276) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 112163608428616) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194345) (lf 1130512367651176462) (lf 16175194345) (lf 16175194345))) (node (node (lf 1400995) (lf 1179715) (lf 140750776483876) (lf 1400995)) (node (lf 17248559289) (lf 1135024762163740739) (lf 17248559289) (lf 17248559289)) (node (lf 9298167940976408625308) (lf 8855211866882985787432) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16577896665) (lf 108862053597220) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1335429) (lf 1153056760913395896) (lf 1130512369261789222) (lf 1335429)) (node (lf 127005875314855) (lf 112163273441356) (lf 1153051258119880742) (lf 127005875314855)) (node (lf 117111747322053) (lf 11543904300) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818524) (lf 7379517376979811090472) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 756683911430455428) (lf 3293443) (lf 140750776918086) (lf 756683911430455428)) (node (lf 129753983303820) (lf 17046683683) (lf 129753983303820) (lf 129753983303820)) (node (lf 1925323) (lf 954868683783176256) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 7527136372163099492404) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956873) (lf 3178809) (lf 7969822176946659196936) (lf 9731956873)) (node (lf 101167217918100) (lf 819749701120606252) (lf 101167217918100) (lf 101167217918100)) (node (lf 64327403610133) (lf 116559775957036) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 1130534357481406472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3309929) (lf 9076626827968315326484) (lf 1269899)) (node (lf 1466523) (lf 954870336271843392) (lf 1466523) (lf 1466523)) (node (lf 14564384969) (lf 139652339056726) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781798452) (lf 1130504671472320532) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630585349) (lf 14020088513050675216444) (lf 1130512370469748792) (lf 4630585349)) (node (lf 3825541159) (lf 10940039198) (lf 7969885260326791331908) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 1080949682140479516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827427) (lf 8855446054063609479208) (lf 827427) (lf 827427))) (node (node (lf 42333143932933) (lf 3244301) (lf 1130534363923857512) (lf 42333143932933)) (node (lf 131403384971431) (lf 1144021518205829148) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480269) (lf 86871887822876) (lf 15906480269) (lf 15906480269)) (node (lf 13282160193960349040680) (lf 8855355995265201438784) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 8560262102494514708488) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1144008871808360492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 139649654702126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13503584176538450182190) (lf 828747552983023628) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10551960982613777399822) (lf 3195253) (lf 7969876227838769135638) (lf 10551960982613777399822)) (node (lf 1564735) (lf 954875276826345539) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 8855220867485170778140) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 140754333892628) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 141304358953199) (lf 891820488761327684) (lf 1543577607)) (node (lf 101716168335497) (lf 13087703092) (lf 1153055658179723332) (lf 101716168335497)) (node (lf 57730333745221) (lf 963862688898400296) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 7379517379178834346028) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3440925) (lf 1130537662861443182) (lf 112711552868493)) (node (lf 4362444841) (lf 1134996726899245086) (lf 4362444841) (lf 4362444841)) (node (lf 16040648847) (lf 94568603549726) (lf 16040648847) (lf 16040648847)) (node (lf 132506789159081) (lf 9298240000213807661152) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087519248530) (lf 3440973) (lf 1153022669072302092) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 1135002771931029550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 123157516910646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718383) (lf 140747891376140) (lf 17114718383) (lf 17114718383))) (node (node (lf 15101075601) (lf 3473789) (lf 882806686598234148) (lf 15101075601)) (node (lf 12819292319) (lf 1008922871206674499) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 9371909846634584522782) (lf 8389369933) (lf 8389369933)) (node (lf 16577781975) (lf 1071941933532561430) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208417415) (lf 17249050849) (lf 140750642962500) (lf 11208417415)) (node (lf 11745452171) (lf 14228414548) (lf 1153055659521900632) (lf 11745452171)) (node (lf 15638012101) (lf 900815592649981998) (lf 15638012101) (lf 15638012101)) (node (lf 7852564517) (lf 9372026947921477763116) (lf 7852564517) (lf 7852564517))) (node (node (lf 1215997190170861574) (lf 3211559) (lf 1153002877594271752) (lf 1215997190170861574)) (node (lf 16308953267) (lf 918841537642201128) (lf 16308953267) (lf 16308953267)) (node (lf 16174882961) (lf 100066832859176) (lf 16174882961) (lf 16174882961)) (node (lf 68727060930637) (lf 1130494775062216712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532423) (lf 3318163) (lf 1153030365788028942) (lf 118208171532423)) (node (lf 106115288703145) (lf 878307492667850806) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571222) (lf 138551887888456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952557) (lf 1130531059349127182) (lf 17248952557) (lf 17248952557))) (node (node (lf 88253503491431971867082756) (lf 107212988088350) (lf 140753058463780) (lf 88253503491431971867082756)) (node (lf 581699) (lf 1080987066810892384) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 6715398561528040243240) (lf 6510338079) (lf 6510338079)) (node (lf 17249001657) (lf 127553751547940) (lf 17249001657) (lf 17249001657)))))) (node (node (node (node (node (lf 548869) (lf 17248985305) (lf 138004682096676) (lf 548869)) (node (lf 1368103) (lf 107213927612460) (lf 7231952430489609371686) (lf 1368103)) (node (lf 1663171) (lf 1144037463741677664) (lf 1663171) (lf 1663171)) (node (lf 17114603743) (lf 9297942731852075089960) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188972292462395396) (lf 17248952513) (lf 1044943975603830854) (lf 1188972292462395396)) (node (lf 7315234859) (lf 14362894422) (lf 1153055660864077932) (lf 7315234859)) (node (lf 15638143177) (lf 864790094165835828) (lf 15638143177) (lf 15638143177)) (node (lf 15638241477) (lf 7379517380278345973806) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3162411) (lf 972852292208590856) (lf 96217938911371)) (node (lf 64324987412501) (lf 1080971124227833896) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 117659019165736) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 891797947497889800) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3490145) (lf 675621310382129172) (lf 963870386419851410)) (node (lf 516157) (lf 954870335600754742) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 131955086458956) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679219) (lf 1130538755930636302) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597575) (lf 1024123) (lf 1062940781927301158) (lf 1597575)) (node (lf 127005875298439) (lf 131952335257712) (lf 1153029269094957112) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 13422952520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821471) (lf 9371765736944066543656) (lf 17248821471) (lf 17248821471))) (node (node (lf 900812294115631236) (lf 3514795) (lf 1130533263338471512) (lf 900812294115631236)) (node (lf 7449468971) (lf 756694358065217564) (lf 7449468971) (lf 7449468971)) (node (lf 12249124504285601153092) (lf 954875280852942924) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040927463) (lf 9298059832039456702516) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187981) (lf 3440955) (lf 7305793433487435923464) (lf 1187981)) (node (lf 1499191) (lf 918828887084392492) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 139649520484396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 140746615382024) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85837127663780156267462668) (lf 3309933) (lf 9076861015148939018260) (lf 85837127663780156267462668)) (node (lf 1126004372394033306) (lf 1080971125838446656) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761931) (lf 139654083887216) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 972862741596012564) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 9445872513900345131228) (lf 1062950677531951160) (lf 4630683653)) (node (lf 57727112241161) (lf 13087604776) (lf 1153030369411907652) (lf 57727112241161)) (node (lf 14430036103) (lf 900806796556959774) (lf 14430036103) (lf 14430036103)) (node (lf 942147) (lf 7895990184446622285868) (lf 942147) (lf 942147))) (node (node (lf 9887797121270128132100) (lf 3326223) (lf 140754334580840) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 864777994370547742) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958091) (lf 100066027552796) (lf 1958091) (lf 1958091)) (node (lf 16175145191) (lf 7896161336625625464904) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836931262867980292) (lf 3162439) (lf 1153040260990173192) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 900815587817930787) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 116560312827956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194343) (lf 1130512367516958732) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966579343) (lf 3252619) (lf 9076861016248450646038) (lf 14966579343)) (node (lf 4228309039) (lf 1008918473160097859) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 9298077833243826683932) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 828747553654112278) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764852231) (lf 9408965512754617893054) (lf 1044942872669356059) (lf 4764852231)) (node (lf 127555698237606) (lf 12885426211) (lf 1153040265150922822) (lf 127555698237606)) (node (lf 13490512069) (lf 864785696119324716) (lf 13490512069) (lf 13490512069)) (node (lf 1597603) (lf 7822284272944942678060) (lf 1597603) (lf 1597603))) (node (node (lf 6346382602072256233604) (lf 3408159) (lf 1130538762775740532) (lf 6346382602072256233604)) (node (lf 1369155862459154472) (lf 1144021518340046878) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1679505) (lf 109961766567966) (lf 1679505) (lf 1679505)) (node (lf 7449960523) (lf 698134917183275016) (lf 7449960523) (lf 7449960523))) (node (node (lf 47830836371475) (lf 3359063) (lf 1153051256375050252) (lf 47830836371475)) (node (lf 35737953558569) (lf 918841538447507508) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 112163071557696) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211049) (lf 137998239039502) (lf 7584211049) (lf 7584211049))) (node (node (lf 123158188507280) (lf 3408255) (lf 891820483057057828) (lf 123158188507280)) (node (lf 9371810785588483047582) (lf 1135023667417153620) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304989) (lf 6641602578033813061672) (lf 15101304989) (lf 15101304989)) (node (lf 135805995245751) (lf 140754333909014) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 155659) (lf 16443449529) (lf 138005219033124) (lf 155659)) (node (lf 88859811084653856798556166) (lf 107214464483380) (lf 1153022670817132582) (lf 88859811084653856798556166)) (node (lf 46734143692805) (lf 1144046255204073539) (lf 46734143692805) (lf 46734143692805)) (node (lf 2089183) (lf 7379508369780556333096) (lf 2089183) (lf 2089183))) (node (node (lf 1188989886728839174) (lf 3162371) (lf 1071965573368102982) (lf 1188989886728839174)) (node (lf 7315234853) (lf 16107044899) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 1135006071808557108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1099008067021611204) (lf 7822320302841473335342) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 10671480967) (lf 3244337) (lf 6789149491433807593480) (lf 10671480967)) (node (lf 64324987297813) (lf 783720896249823267) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 139649252048936) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 972852294557827080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 3195235) (lf 9076473705580984451092) (lf 1269787)) (node (lf 417835) (lf 1080963977066709046) (lf 417835) (lf 417835)) (node (lf 1549291054346977364) (lf 123159530176596) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880243) (lf 698140415546802196) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 2056435) (lf 1107976778201088038) (lf 1335443)) (node (lf 8486322021408760414342) (lf 138551552508028) (lf 1153040264211398712) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 15033565280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843417) (lf 8265042157312772997160) (lf 1843417) (lf 1843417))) (node (node (lf 11476770955) (lf 3211529) (lf 1130538760896692312) (lf 11476770955)) (node (lf 7449468943) (lf 918820090991370268) (lf 7449468943) (lf 7449468943)) (node (lf 13758980293) (lf 1080980468466057300) (lf 13758980293) (lf 13758980293)) (node (lf 16577847527) (lf 9372080995515052818484) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570224147) (lf 3375425) (lf 9076680864566774104072) (lf 5570224147)) (node (lf 34638441930791) (lf 963864884029186092) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 109962840309806) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298240007367613317292) (lf 698136016963354636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 121506572181645) (lf 3244399) (lf 1098960780235407382) (lf 121506572181645)) (node (lf 8389140541) (lf 1144021520621748288) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 8855148809891132719132) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 1062934734143586324) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 1139548161054703836) (lf 1098979474550980664) (lf 13221568645)) (node (lf 31338833158153) (lf 13087637548) (lf 9002983993249698086980) (lf 31338833158153)) (node (lf 1646665) (lf 774711504548495400) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 7379508371979579588652) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3162391) (lf 1130537662727225452) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 918821190502998046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630351) (lf 116558702215196) (lf 1630351) (lf 1630351)) (node (lf 16175145189) (lf 8855401035659521736776) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 3293511) (lf 1153052355618258952) (lf 117110136283283)) (node (lf 135801968418967) (lf 918829986596020270) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 138550545711156) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 1130531059214909452) (lf 16175194287) (lf 16175194287))) (node (node (lf 15100797085) (lf 3449251) (lf 828753594659684388) (lf 15100797085)) (node (lf 8523341871) (lf 1135019264605519939) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 7379454321087469649950) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 891797948437413910) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 141304359002305) (lf 1130533261996294212) (lf 9597689991)) (node (lf 127555698237576) (lf 13423108168) (lf 1153052359779008582) (lf 127555698237576)) (node (lf 14564270279) (lf 963864887921655852) (lf 14564270279) (lf 14564270279)) (node (lf 7852597349) (lf 7896107278036934131756) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3178789) (lf 140754334695542) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 783718698635870248) (lf 3691421747) (lf 3691421747)) (node (lf 1974497) (lf 123155906297886) (lf 1974497) (lf 1974497)) (node (lf 16040943787) (lf 698139315229851656) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044239291965458) (lf 3539287) (lf 891790796242845710) (lf 10256777044239291965458)) (node (lf 1405158271937314856) (lf 963869282075697204) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 118211661586583) (lf 131954281152576) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363565) (lf 882790748645785614) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 352291) (lf 116561319460899) (lf 972886377069330468) (lf 352291)) (node (lf 1441187619047702584) (lf 1008923977362178134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 7822194198753371848744) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 138001057775652) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1106053) (lf 15638143161) (lf 1130504672680280102) (lf 1106053)) (node (lf 96218610196615) (lf 109964250185800) (lf 8560262118987189125158) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 10470162460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 9297969753449839362088) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454789) (lf 3227907) (lf 1107994370387132486) (lf 92918464454789)) (node (lf 11611226252) (lf 16912769148) (lf 11611226252) (lf 11611226252)) (node (lf 1679563) (lf 954863186225037366) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 9298077843139431333934) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 3359031) (lf 1153012773199069192) (lf 79724190736521)) (node (lf 134702591025331) (lf 810742501865848876) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133264076869) (lf 105564659515436) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104396091597) (lf 1062934733338279944) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286299) (lf 3211625) (lf 9002758786880050085908) (lf 1286299)) (node (lf 1564827) (lf 900827140743299136) (lf 1564827) (lf 1564827)) (node (lf 119311441764553) (lf 123159664394326) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329415253) (lf 747682760227078164) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 872488965) (lf 68727329366077) (lf 882806692436803640) (lf 872488965)) (node (lf 31338833174565) (lf 10469531676) (lf 1153052358839484472) (lf 31338833174565)) (node (lf 12027664485213765386246) (lf 774704907478728732) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 876645) (lf 8855355982071061905448) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3326217) (lf 1062977065811017832) (lf 1155085)) (node (lf 34637770711055) (lf 1080971123422527516) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480325) (lf 1135030261064368224) (lf 15906480325) (lf 15906480325)) (node (lf 15503777959) (lf 7896107289032050409536) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3522881) (lf 8707754990291166740488) (lf 14161191059)) (node (lf 65424633258007) (lf 1080958479508570156) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 123156980039726) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574767) (lf 137998104821772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52228882882575) (lf 3457393) (lf 7305658333195195957270) (lf 52228882882575)) (node (lf 4094009373) (lf 1080973874818842696) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 7527046286976412385308) (lf 1810587) (lf 1810587)) (node (lf 16443547829) (lf 1107970730417373204) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 882786900221427845) (lf 14093884496544902398014) (lf 140749837656120) (lf 882786900221427845)) (node (lf 7046897705) (lf 13087653934) (lf 9076861041537218084932) (lf 7046897705)) (node (lf 57730333745223) (lf 864783497096069160) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 8855247897879028072492) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3326231) (lf 1130538762238869612) (lf 95117487743109)) (node (lf 4362461225) (lf 1080953531370700830) (lf 4362461225) (lf 4362461225)) (node (lf 16040681671) (lf 138548935098396) (lf 16040681671) (lf 16040681671)) (node (lf 128108474212521) (lf 9298167931624653324364) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283269) (lf 3293515) (lf 1153003977374351372) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1008913530592428078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 112162400469046) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718439) (lf 1098963530625744908) (lf 17114718439) (lf 17114718439))) (node (node (lf 12953297041) (lf 3391869) (lf 1098969576328445988) (lf 12953297041)) (node (lf 12953575583) (lf 1144026468625399884) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 8855211861385427648542) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 1130531059885998102) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 141304358904001) (lf 1130537660042870852) (lf 10134610055)) (node (lf 11745468587) (lf 13691543628) (lf 9076861052532334362712) (lf 11745468587)) (node (lf 119310502125705) (lf 810743600102408238) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 8855355984270085161004) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750407) (lf 3309861) (lf 7231763262812585050120) (lf 25840603750407)) (node (lf 12148170899) (lf 819747502097350696) (lf 12148170899) (lf 12148170899)) (node (lf 13758963857) (lf 94569274638376) (lf 13758963857) (lf 13758963857)) (node (lf 68726792478797) (lf 85221278253064) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 3359067) (lf 1153022669206519822) (lf 118208171532435)) (node (lf 106115288719529) (lf 1135014320561684532) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 116561655005256) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952559) (lf 972862741193359374) (lf 17248952559) (lf 17248952559))) (node (node (lf 1466531) (lf 1597584) (lf 1044953867785797668) (lf 1466531)) (node (lf 140750441922744) (lf 1135024766928781398) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826911) (lf 9297933724652820332584) (lf 1826911) (lf 1826911)) (node (lf 16577896633) (lf 138001997414436) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1597573) (lf 1108019664322756792) (lf 972868789379727398) (lf 1597573)) (node (lf 127004935774343) (lf 116557896908867) (lf 1153052357631524902) (lf 127004935774343)) (node (lf 125907571875973) (lf 11678122030) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556818520) (lf 7896026211044618059816) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 900799099506311300) (lf 3350935) (lf 140754334302278) (lf 900799099506311300)) (node (lf 15839109260) (lf 17046986878) (lf 15839109260) (lf 15839109260)) (node (lf 1663115) (lf 1080969473349779520) (lf 1663115) (lf 1663115)) (node (lf 7449927719) (lf 7527172400960118521908) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3211577) (lf 8560117987306438590472) (lf 9731956873)) (node (lf 134152768102578) (lf 864785697394393132) (lf 134152768102578) (lf 134152768102578)) (node (lf 64327672045637) (lf 117659287601196) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127590573) (lf 1098963530357309448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3342697) (lf 1153022669609173012) (lf 1286173)) (node (lf 2056371) (lf 963875879145463872) (lf 2056371) (lf 2056371)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101522781667380) (lf 882790749048438804) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1409392645) (lf 14020088513050138345532) (lf 972878684984377400) (lf 1409392645)) (node (lf 2751782921) (lf 10603749406) (lf 8560181070686570725444) (lf 2751782921)) (node (lf 14430052551) (lf 1134992877669023772) (lf 14430052551) (lf 14430052551)) (node (lf 942183) (lf 6641611587432091074604) (lf 942183) (lf 942183))) (node (node (lf 42334217674757) (lf 3162383) (lf 1099005862830047336) (lf 42334217674757)) (node (lf 131403384971407) (lf 756694358199435294) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 92369446043676) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 9298077853035035983936) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3227973) (lf 8707836055084459556872) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1144021519279570988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 100067638165556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735787) (lf 1130504670935449612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546511) (lf 3277173) (lf 1153029266813255702) (lf 10671546511)) (node (lf 4362592311) (lf 954875284275494988) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 8855247889082935050268) (lf 1826971) (lf 1826971)) (node (lf 139104664330421) (lf 85222217777174) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 9445881521099734106334) (lf 1130512371275055172) (lf 2617319431)) (node (lf 128105521160359) (lf 12214255651) (lf 8560262136579375169606) (lf 128105521160359)) (node (lf 48933166948361) (lf 1008898685172187176) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 7896026213243641315372) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3473693) (lf 1108016360619688046) (lf 95118293049477)) (node (lf 7583670313) (lf 1134993975838007326) (lf 7583670313) (lf 7583670313)) (node (lf 1071978770662473870) (lf 95668115193886) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15638012073) (lf 9372081028500401651824) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087049461892) (lf 3457357) (lf 8707745985290935238668) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 1135014320159031342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 131953610063926) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 140754333827084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 105563720745104) (lf 3506557) (lf 1044936275599491108) (lf 105563720745104)) (node (lf 17114325175) (lf 1008922877850550356) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 9298239963929923944478) (lf 6241755165) (lf 6241755165)) (node (lf 16577781943) (lf 1130537656955863062) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355901063) (lf 17249050817) (lf 140750642700356) (lf 13355901063)) (node (lf 15772016811) (lf 14227767363) (lf 1153056759033544792) (lf 15772016811)) (node (lf 13490495625) (lf 918829991159496750) (lf 13490495625) (lf 13490495625)) (node (lf 6778560549) (lf 7527082325669036064814) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3227943) (lf 6124994647185017716744) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 954870334661230632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069563076752) (lf 105564391079976) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 68727060930605) (lf 828747552714588168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782210711) (lf 3375457) (lf 1153040261392826382) (lf 118209782210711)) (node (lf 12953526453) (lf 900819991971561526) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 139651399532616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952553) (lf 1062934733740933134) (lf 17248952553) (lf 17248952553))) (node (node (lf 88255274414894044227608610) (lf 92369916657704) (lf 1108015258624950308) (lf 88255274414894044227608610)) (node (lf 614467) (lf 1080987068958376032) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 7084333443002902364200) (lf 8523604055) (lf 8523604055)) (node (lf 16577798361) (lf 138004279394340) (lf 16577798361) (lf 16577798361)))))))
set_option maxRecDepth 524288 in
private def p41223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff4350854d0875267e4cf8904a80b005c013868d0a6610b2a01c26b1a01500600b802327ff14d40ad53fd92fa240a9fdc65d0ebd15962b285610b954fe69f986c0a7ef1b049fac43927e74d6c4ca53f1855a083a9b1c3fb0cf6146420c4581916e24b44a88438886f0ff421b446d880a11b49b1457f8afe16e42c053ef8a0e15f29f6c7890d1a19a29f5c51b08314d96346853326c94a7e201929ea7d300f404653e780a206a49cf53dd86764f724cfc92d133e1af26bcc54f1af14f96350855708754f8e9e08061133a023445ac97d11694f8603880a286bb1acc03a844c86b70d6c1c9835ca7bf012c08b93aca6ab07ac9aa53dd83da4f329edc07501454f660c481870036040c04f53d781f24f5647f88c3938e230a9e9c56908994f4600d801703054f3e9c0808ca79b1a640348210a7972404469c9b111a54f26131848d01494f1e0c988290bf60f4442b929103754f16304843f0af14b8604092e0a787183c3a5885ea5d70f8c975418b875e0ea41d58e58830f062c0118186a65b1f6c996472f82660562395c72f0c9a1caa9e0c6970d8114b629685caa77f02b4073423187ba0f8411853bd99ca33841b18ce2a7770f6c1aa53b9826606129dbc64b0c9a1d7a9dac92d133d08060f58041052608029d9c13302bd4ec60aa8320a75f02b408a53ad815a03aa9d5c1f327531ad411853a787aa4bc29d2c9ed12570e4449c892a93d30d044f4891b939e246a9d1c299053e09e407453a18a3a351a9cfc0ad01d14e760ce819701d14e6e2848792937b274c4de4315862a05629ccc1f504f200ca9cbc06126e14e561998210a727009433453918d4a10e61fe8438a71f0ff4036843aa71b23d44dfc9b1137d4e2e17a83a6a7130e8414b538780aa056a9c2c1f30d6219a29c1c211270324dc456537f811623c6478937d93a622ba9bdc999121f271c48753798d7e4dde1079375926e26529b9c9d112154dc61fe843926df022c9b6c94713a222b29b5c27705894da682883091f694d9e29189db12cb273c4b253658806120c9b1c04f08594d86334882f0f1a172a4ebc1eb25ae0812450c9d71142260430d535f8ba620e220bc3fb082d4d761fe8434a6b727444a34e1d866638729acc1eb04014d5e038809e9073209c41c483b904e0ed441d5355861219cc0228202a6a719c422e86c0a6a307b40348331041e4d3e1b588fb13a22472058c277016204529a6c7bf10954d2e099815a81e3184c1f2886481db03b400c80f0a69320b430587ed10c54aae1c6838725554d1e1ec882d0fa221d443145a787721c1441f44ad930e262449a44a98952169c25653458b9e163430b5343905617ac3d8884ea6830f64432533f8322186c28e81a2909b17bc4264161893a20c4307875110ca0e54378415d9056212c42687890d1219a2053c15d00360582052c0a7002e029244ac0550851224e00a889511254cf641687d110c616e43c9533b8c3a216499cc9e312fd4cde1f18866a66b1a1c213533383e60d1c12f822ea6631d9c34986c2a65f19cc100530d880a4c32996c3df10c14cae2b3844c86a30d441a683a68bcf079c2f381dea6170034000930aa6531ee440f5327880a11c4355844ca64b0bd41ab532380aa057a990d30f123d4c7e44381e692e727444ca489b913625cc2c841b1832e06c298ec1330311219e4168866924326c4490531b8d1612fc21353198bd2172a969c00b00024b4a465c9d3119526ae4e889aaa62f1314265856f0b953e0e7c18f810b954c569878996928725f44a153138356172a988c1bf030600a408a52d382924b4c2c8530f93a623c2986c56908de113247cc51b1aed227e44f88f8816b067405a530b8ce21b04965841892db26c44b948e592da2392982c4cf26094bde97b88e4a6131cc416548ab91ca22ac983c97f0c394c1626682caa60720b411886b10d6a219a980c6b5045d4bfe0f98230a5fb04e40c152fb8266060a97cc11305954bde4f2897ea5eb054c0a68032a5e7044c978c27705954bbe2f4853ea5db4b6430e52eb905a183c3ae8864a5d307cc35b8230917b271c45e52e78706343a466c9b1119926964e389a4a5a74b4c46552e590562132971c9d312794b8635b822ea5bf26944e3893ea5bb25fc4b3c9e512cd4b6e46d8980a5b34a5c4c0496d93ca27524b5c98912d9228e451896aa5af250c4be88f6a5ab17bc26152d393a625c2968c915139e2372967c277052d4b361c186df104121864168860a59724f44e989969d170f141e78e8aa5931ba439352c7922a273c4ed52c584ee0b1a961c8a713bd26de05b86f32575229645289b6a55b0edc95652c193c6275295fc35f07360b3a95ec1f503ee0e9a95dc27705354ae647d89d112754ade4158723109d4a8641392a0a56b4a8c1f752b39262236e4ec88da920f09dc14b84bd05312246448890704e94ac620384090b951576281855ca55f04fc3ca8540a55b1784955c6ff107d4aa617a92a784ee0e9a952c1910bc2068a951d29712614a862f0883ca53f1a34216529d91de24de4e888fa915322a449b498d91222634324529b826600ca94cc5070a814a5e4ec89d6a52b24bc949c9e511c94a464f588eb931223aa4f1c9e513c54a3e05b829aa51b278c4f2892e914f229c4704621832217541d681a28c3f064c2fe83c30375169631085a50c3d4a2e37883a10b95) (q (ReplayFast.packedGroup 6 0x2766121938292e71a644b944818902519a4e9c05f28d5274603b9310939f07cc98149c990624a2a4dcc403293d26c603e94969327115ca41499180b651ea4c4c765286d261e02f940a8c7b01a431e497d88064fb24bdc06d286525e61fe93e4862b01b4a294135826a0c524bbc1eb265d169e41385a692eb174c955496190564d320d1c191034506f60c981bc9083209c42041ff83d607fa102c1eb040907f60f581fc840707ac10141a5832206920d3c191034d06860c881a088370fec20d41bb832606ea0dcc1930371084e0f68212841707b4105443b87fa10ea107c1ed041d08360f6820c90ab20a442a485b9052216a42bc82910ad214e414885292bf209c956483d904e20f221ec3fd087920fe413883e90b320a442c493988ba4de2476c93911d9238e49c88e2924b2624492495b9312261a496c98912c122de49688b6921325f4484489d92fa22724abc97d12e9253e4be894e91ab25f446a48c592fa2312340c9b90d0125564dc895e92a726e44a94131939e04c248ac9cf1229244e4ec89129133276444c492993b2256a2d6c9e50b59245e4f28916924f26c44e442f393a60bca13ac9d304e922ee4e988ba892b274424a488f93a2223a340c9930d0119264c886488b5b25dc2d6492592f616b2489c9790b5912564aa84949213255c24a439192520e42464c92707212266492839085e7244c1794275921209d2098c8c90261005644c8014912f225c00a488f911e005244ec89d0029197632e8726a84f019ca13540f80da503aa10c459284108c60f98230a73720bc9cd42018cf208029e1c82d27854e460369390909b20ac426535584a24d5244ac40311294d064169340a637100c98d533588064cd2986c07f261904f60cd813c8f2720bc3c9428183ea0a0242fc82d10bd218e416886290cb20b4432422d83e608b2115c1f3045508a60f982288853100c214442f880610ba378c8310de1212e415884a909320ac42448479056211a226c40508990bfe0fb82fe8a23102428841c983320722427c82b109d4a861dd92a08857100c21544278806109a980c07d260151be307946e936b1acc4da533380fa4cca9a4c3df269103c641680f0a5d3020497452b78bde4adaa4fc4b9085552761cd839506ad10d634b83fd27f210d2a49c45d2925526e12e92e084231a640f6949104214f362d68391293625ea9e5c06903da4f4c9e593cca7d711749f55379808e4faa4b9c24126f10d7623b84050ace0d7247dc69711f625cc9e049718d1625c2954c3db2551238647083912937262449454978266525aa4cc30102bd50c6039825d283524164968904928f0914a1848fb83da0ff447d89470422506421d549786a606229bbc1ed26620ab49bb537983da0ab43b39378a66f182c99b549587d20dbaa49c04726a64b2c9f55491a6ea1b02980c1f306a64c029fad3f50d7d523e2e08582a91b18242be548b83e60d2435a822aa83707cca0d54899302258e4ec8962a7d70fec33893eaa8fb0ff4a3e4539826e172a296c5390a5910661fd8418a90f07b4108543183da1a64a1853a980fa07cc1a993a8a90b06a40ac54838cde4f02970c1f325c1520601c808ca8ff042c019547d8a9e10ea9f8c1ed27e14b861a392e0a8f71a64a0554798ce21a4c3b386bea8371ad4a0d54778dd6172aa3ac295074d51ce37488430e494ed645b93b50d7d51c69da88b6a8df1d7499b542d8ae650b223ac07f08e94cee47d89d1138f22b4043452b8a56172a26dc4db0b9526d6202807f0aee11324c7c73b0c9226b44e9898e935f17a42a0442d80aa10b4215853928d9231e2fd933a80231a6c00840fd85561a940f683fd28de26bc4da89c7125a252c47f88c7087a084c0b580fca8df1b8c3b2873a9347274c4d1546d892e172aa35c24328d30ccc9a7893ca8cf013c05148bf93a222faa1bc2910cee1294a1b42e983da0ba2a32c04d0145518e39d9461920a24b44da49238d0e248aa2fc11d013d5176027809ea81b183c95849cd820a0292491c5352819235e4f289230721004637187cf138a27344e9892d131e235c324801102e1516e36a8668a79f4f3ca05c1ed047e502aa2cc6830dd21db43945457916e24b44a88436a8ab148470854538662503aa28c04d013d513e0f992e0a89b4f5407d544b8fc20d6a2a3c04d0139150e2a185b10a8d51263f0857ea88f100c21654458872510e07d94419186252aa1fc5c10b7615e2a1ec2911a354dce025812301390ba610782e926e623eaa1dc04b2873048c04f48cf93a2233a31ec63d0c6a50c61988210a72b17042bc49718806014ca18493d83da4e522c9c93d0a36274c4b88592a86f1b8c38353d3825605c223ac6ab080a11d49e954358cb2196c019543387fa0cec9f2940f27fb4ff44a75431898210aaa17c05d011950b62b685caa85718242e5532b880a1aa423a932aa8531a7439d54278d3a10e2a12c1a900a203a2a11c7d10cd1508603094068f171e2c1d3541f93a6263c324422f83e608ba4e1c9d1138550760f6805f272b1a8c9ca40918dd21ca2047c08f00020242a0dc349045d50662a4832703115036201940ca82f1a949cb541591b6239aa09c27f074d4df69be893ca82300f49b1540d80aa5032a07c1ed0d4a0842999c6ad26655036240842ca70707b41989383011d502e155820ea81306a4028934aa80f) (ReplayFast.packedGroup 6 0x105c96586beaa5f0194a9755338aea54c6244943aaa4b01bc08b809eaa0f010414693588907120ca929280a9f3011c1848202a90f24841b7528b80da01c404f8035009647fc8b2828d26b223bc49b935b281e0c9c94593f98a9210f24a3c0690662521a241d3f9243608f42ba8699090649ac23b950727ee1af44ca89372816251c8c0806909ba471c9418569055a0834193928aa7ef15d4338866f24ae4d9494249478d32502c1079181055a53e2241d3f924361a6411e857500da4fdc92b936509064a14337812928ba251c03789372302265435e8761251218b427f84b922ca54be0559378a7ef4fe490d806d0d3208f4338845327ed4fe62ba848923fe4fe418491a72a5b01cca8b53f9aa4a4a0412b93f900e654ae094809ea7f3013c9fc9256aa4b15d44089288a7f347fc33880492a2a080c935930f2a0e265c9fc86bcaa2f04a4a2855158092114c10193152781544e17a83db06b14dee173937b0d8954462d7857ca9ff01cc05154fba61e265c35f4575825215d2a15c50728555066024867f2a4e0c249a6c945113e080a2bad277269a15d4935951323fe506401a804f009a012c92b91a722ca114428d828d2a3150669a6807129fe49dc9a6857524d653ec94091ff00e2506433f9514a83353ec94091ff2a2601c4a9295172832495c0998049234e549c4a2889f04060c24a88809caa4b53ec94091ff06025492a94c06d0d4a4fc2a93c51b08315496a898071013a027c13084852436495c02482032a4752e44775419aa2601c4a9188fd12920274130921b00da1a94a0794190875548e03892e32a465456a8a9256aa47012420c85130a36057c8d3551780e25456242809ea9f747fca89869708ae19cca8a94fb24661b044cb899525c64c3c9ad9355234e04cca4c92572a2e0c04185815f0a764a12a8bc203000210e2a8ac035009e01340259257234e459428d828d2a4153ee33980712992027c12e921b00da115c34b951300e211fc47d9257026653eaa89d1ff049a08d4124928124364ccc9194575a69a01c493b9513006a013c026804b24ae47fc8d39165053e146c14695152a424a04956856f0aea548c146867f21ae434ca8c93592a2e23cc47b9181121e250c26284cd0836172c9418c6d09420abc2f182e70ec213faa90c24d08ba5462a8ac44f08f254641269280aa274d342399356aa174c841b755078ece542a9fcc6932a154d369a6926b08e64d3493580752a26546c8b2534da38e4fe48c080632a26459402592770a9e541c9a6921b00e6525c050928104661a5c22b91ff087619cca8a534d8a9e018c02582ab0d4a4d34940952112a22414a54952384660292a90c54f08761144a8ed2570d0e26e29a6c6a508ae09049a6843aaa0f471c2a7918100c6113c24592810d2e10ec4a889052a0e486c12094a8aa0f113c8e3854f2302018c24592810d2e10ec4a7899d12924b8c039847f24ae24e48d3854704664d4a9fcd51322ca012c037809d238e49dc11991ff2a3a113ca83921b04c24a04339847324d601ac2a7869727f154569f993c0aa0f113ca8a8069040e47fca838263250219cc4b9951f89aa4a0aa8ed51322ca01bca8dc04b013d546633f935925ae1062a8bc45129f94fe69fc843aaa2b11cc9355513816e47fc14f828d183954461319232aa1f3094a86c2d31839226e44d894c928f51744a38071238d542e2669282aa1318242bc55078b0a058c218857f0a9e486c919835b0662356aa82c8cd11e9540e0278485014154061b0835b0662387aa7fc44f013d53f6267926aa7bf012433986bf132e4b8c987841726b2128414193dea9f7524c8d354f989ba4a0aa4cc0490832080c2899498a9ef1a64123820ea9eb017c1239480a9e70b0ca78c6b125fd4cfe161933ea9df00cc0ba8114a9db0f741ac452b8a6214aaa75c51329d30c0405354cba9964d72a3ec06b28f951063d28668852b510421b40af852a1bb405754e787a60fdaa72c61b1226260231bc63729bd510e0339427055e510aa71c6b50459538613f8668846308c4a6b54df855e1ceaa6ec53b085d536e34b867127ed536632a8724a9af18440e440af815e0a02a6ac23d0629534e30a81e2a9a30f7c1d354cf833e533630a81e0a99725b44a654c980e20272a63c68b0e49531646d8620a9871a2c21754c180d2251aa5fc31b0a79164e2c98938a97b153c61654bb866a15446ad54b9a6b64e42a5bc6e912f952d63388210a3b3476c3f891d8a967053c09e54b18cde1b02a57c67b083152b629a9446a95718441ee81c8a9530aac107532f8d4a0aac9974897912e03eaa53c04f0d0e10aaa52c2f5063d4de61559378a94703eca20843ca9435134105549f85ee04f2a19c51b2865525e13080730141474e8e991df0482473aa41c635082d225e46188968d8b1b1431a86c2a53f14ec94f547b80ea4ab2a35c6130391514e24d80b4a86f3fd47fb85caa57f0f6c95f51b186620ccc8d85433a7da19c4023899725c61062a05c06505561a6410753ed8ce21afa9f2d39127fa503a9f1c06727054f66345842aa7ab1b543ff880b0f2619a29c1d3910d4a0aac9a6537981f64f54107534d92a2241410751d384ae08f48e9533f8d6208b2997d44d04254c464668014a6071adc22652ad8d561132955c5d5267d10b6201842c81fb019407e528b80ee4f624f2c45b27c5))) (q (ReplayFast.packedGroup 6 0x1b0c246d4710d81031609892810582015415b929f250a19bc09a921b0906452c1239181015600dc02d83450a6a10a425091ff018a22bcaac808a818b120c8a5803711764c3c0628203033e53a215bc44f026a486c241914b230204c49408699048e0ac636188ad126e261a098d1810906452c01b82c1026a486c02d892324ee55bc93586a508b204c4246955e82630b0449192770906452cab7926b08b204d490d86a507fa1a1c1a286a7230202ac01b8055027e07b402d90d121aa10ac25087750dc208cc36188af115a22ec449893726b6031c062820f281e51f421d83b705620adc178854b026223222c0c03908be549a0fec30903f90b068d3848322960b0491981352436090c01c918100b60d1404388ad126e52a435293f68583469c1609281026a486c241914b048e00e48c0805b2676502a160c483229647fc01c918100b60af44069284826b120c8a5918100b6160494091c7246655444069285026a469c8ff82bd849619f41879572826b160494091c72466097c9999289068a1ac4241914b23fe092c09a92570d0e248c370846b1a0d04d62c09281238e48ccaa884832296460402d813511ee22d4a8f808a826b160494091c724662034942867d2aa24d64a83916500a2160494091c72466097c944834521ae434c68582d519f20b0415e81a9026a0e9aa4cc67f2931471e8ff91810b02550c9404d07a4ee49ac2bf91c70a9e341aaa1c4832296095401d805b010e22bc98795472a85557e241914b00b6557aabac8b312420daaaafc46b089e557a2c0d5750b02120c8a58259183613b4680557780fa0d1c11755758906452c22d956f24d555ce101957191ee22d40434581868a16049fb54ad88d252b22c0c4832296116c34b918100b616041199562aadf13341a2556d8ce6541a944c3450eee4a22ab5c28d189d55a649883eeaacf1a5c22d803b2acb19cc31b555988b64fde266926aa50719cc349876729f6541a361c03700b6022a297c05f27e10d16aac9565116a26742979283068a4a0434993f70d85559629793f72ac7120c047914aaac315a42349302aabf10e49354637a76a022a297c345250218dc8e391ff0ce614ba31bc63722ca0d1494084832296116c935846324ee4a0c98686b7099e486c8c0805f057202aca26955e8a5f18dc8b28483229600dc9fb805d010e120c8a583452502118492b846324ee116c935844f0c6e459401b93f721ae434c45788ad261e24dc10195612ac614bc26285628a5f12d42978427112a1a348d3830f250955861a292812506120c8a5808100f65582ab1c48322960d14940845b24d6113c9419303099e558690d955f2301158e2b1855f0b9518de1a2928127ee120c8a58637089e116c231846124d649dc92b805309725574214866b0c961a348ff85130a6a4c34942803b234e471c187812b2a0b541410155558942105aa7ec05103525024397851306024d3420c4637aaa24fdc241914b29fa460402d808d29fa4604941834525021a4c9fb88ad116a26ac4ce87670c6e1afaa7ed55529f9557e15c94f6aabb119c4dc555b933a22d40475555a5060d1494086932aa955661a292810ece4a0a945c68708fa26e21a2d3f70906452c1a2926b00c25564945845908aa459493b9257006e248c8d3955b115e4c3c8ff828d2a0e07f433e8309250a2034919555b8906452c8b28037010d5566941834524d61a74aaac48322964fdc8ff803b272d554e02a929e9373014c4dc554f807a4e5a1a2c4cf0689553633e9506aa971a1ca8e44db89b2136a9f8c69f27e14efe0d48119277d0d1694184832296460402d82af2a9648ccaa9893726b622fcaa6921b0d5a097c07d80a901564594aa7926b0102513c1168345059609dcaaa81a900a2555e09380e6aaab4604aa592330906452c9419553126e553490d825f26b622fc02d82af01f602ac8b2954f24d6513c19380812666471c46791a7025605c42a49326aaa75544241914b00b64fdc4e35551890655448a5554b8906452caa59551807647faaa5c4832296016c9fb954b115e4c3c94491ff100a551c942554fa516509aaa6c69f130d551e1859546aa97120c043914aaa9319fc20b55338d3e00dca9955478cfa080aaa2c4550871550e94488052509550624c86f0aa7f0bd41ac5321a6420daaa82d505029154f628d9518a517120c8a5928b08aa014c92b55338572022c9c0820eaa3f205c22f9276aa3b11ac21554ff8d6e08b2a48c48d08714fde241914b049647fa945c4832296113c22a951c8aeb016ca13848da6da0222241c57527ee4a2c2418233091a4a04120921b00e64dca9fbc48304664a2c09180a4890715d4945848324d601d423b943a89074a2c0258575090648cc9fb86970d4a4a0490d848d04c653fa9fbd28b0aea120c91993f72502048c9e453f7a516012c2ba951f004201cc037921b2302502c47e930f091204948ff93f708a6495c25c842901d614d414191a7008a25da9fbd3f72a3e01cc90d806f23025244a05551faa664a2ea9e8233090648cc12e921b2516471c034826325021a648ff916500820a344bb88ef126e52a48c0820f055a547aa9ec5752a771224a9b5539911e22e4063528b8aea12248b2928b2a6f04a4052528b890648cc119826304ba47fc940921b0ce61a64a8388ef126e502c8c085750912047c94594fcaa6b) (q (ReplayFast.packedGroup 6 0xab4020902703e600cc32c95df045a42dc11995e0964b2c5459284a52bea17240cd85bf033a57ac0f980332bef101426f55f5833606740cc811509e613b4afb80330ca62cdc21595f4abef100c59c95f58eca41c2af7cb15033606740cc8f511eaa1d9415682af1e723cbc0f98115006613cc59c55dbabea576c7a855dd94060e8414d85c903360e5c2db819d0986100c01981f3058e5774af58b152bea57bc7a855f5851a0a4480055ebabd60abc155902aabd717242df85b70b8a3da41568f82abbb06740cc84e70229280e1cb83a10536577426a82c52bd617240cd85b7033a57bc1488a03162a00cc20184c3164a129480c82ab1edd57be79c8f2f1e6a0aac1478b1494070e5c1d0829b2bba135416295eb052257d4af782910ca62c942528a0309da13cc2158b370ed241a2afac291162a198432d86530eea2cdc3af82db14062c7c27384ed164a10ac252887520f957ce1e183ee964b066c0ce8b25165200caaf8d5f1046a092c77d55f19fd208fc77b55edabda09341208fe8abdb3ff411a9022abd70e8414d95dd0336067481395eb0066400411a95ed20da133484586a51ea240041468ae90082194caf8842b089e280c9cb809b1e2d57c67a89001051a57be2738a02abdb409c80082351ea248cc47789372bd357a4266908aabd31a9403695e8abd70e8414d95dd204e3d44201840520da422c02186a500da4004146867f046a4d6447789372bd352a426a8f7eabc7047c08a55dd833606740f980332bba3d44af19000abcf1a5c9cb55e3880641b402186510d620a34aef90b70eea5784119824b0dc2122c78b55e1880641b433f828d008610148458aeb04c23c5c22a95e0abbf281c202908b080641b4229824d12ee2c8457588f7013622d478b8061011557762db85c90806130c20295dd051e19e459495df1e823d1402495e31e9a1da434b84532bcb0934a7d8976abc716dc2e4840309860a3c59495df0eea2ce437e95e31eb9577e14784030b6e1294aef90690eea2ce437e907d2bc72cec402884eabc3018468355df851e100c3b48b390eee41f2aeec4031e6a0a4459484a51fe12c560cd819d162a2c4401955db851e3cd2aecc99d116a02348c080611e5e133c7a249618bd6258244dc54d1136501aaebc0c10349575634586890a79574e2e992b5107d574643d92e4ab9f18343f0817f0af924ce43d85f310964b943d287bc92370efc19e83ef123624caae6c1f503e60b12ae5c1570f72150aae4c17702fa00caae3c5fb105206442ea8912ab8b09f416547bd8e261c2433447ab8f561ef433452dba5b6186aae1d2db0c3957063469553288e038607081b08b7717042dd857cab7f06f4aded2f70c3556ee4f1929307a256640de873101e6137aa47c609291e137a2cbc5070c1210fc2cb93c50af64f1e3e28163278d56e624b84c281231dc404855b78f62212aab9c8272ae556d62f992e4ab67182422384deab631d7416455af87c60b363ec860b10c50b261668395059156b6082874f059556ae43887d9278556a63ec946e8b4f174445085a6ab4f1d34ad05573aae620faad2c2152b47527416355a187c621929fdc5e527f508ae35a822aab3f143c09e559d80f208a2293c52713b5566e39b959987a2180c42c5597893e02d2a74c13f29d14fee44192e48caf195c9fd55958bba20fa188c28506214c260799308ab27183c9a055918862137aac7c5dd0b4d563636d826eab1721f4ac4c7b31095149e4b28526ab0f08849dd55858e2a1c2c3345583878a215aac0c3b50f3220f2abdc0d72af555fe13b81050eba0f8c165557d8e6e2162abdc0cf006555e617a8320aae724944ef556f8bca212a496c92d094d4b1e1da92c71079558e48d88e8aabf1ac411555598e9a0f8c1638079059555464f18858aa870bec285813caa3f0eec2f086f3107d53ae283857aa9d31e5419054af80f200caa40c71925c951ee38d93f781ba0a6a9f5c105274d4df61e8885726db4a440de52c7a58e0c4a99fc32326430e6c14c529f8a0e14f294dc39505314a263e48856a50b0404165496b92d627aa496c92d13bd4a0614b927784f61c92935c53d236f01549ec511182c61f141ac5101842a0b1287fd1b7220201b403590fea20346dc8888069220146de02e805f00c246da92bc05f08b21a94046936d087548ce33f9506a43709248a551ff8492541a8e3c47928f5469eaa3830b2641460602d8086a2cb53e4478808ea2970124aa392d726c5435e03b929aa1ab1a941074d07a6fe541a241c07929e50d1601d937f2ad90b0601c948126fa4faa123c521295d03161a284d5018904d603c933e818b091c68384832296460402d80c524ae00f404588ad126e04d490d94a91a0e120c8a5918100b6031492b803d011622bc98792e3058218d420c851323fe080c18080a72a0e06a48b250d1883253ac1014d07818a495c1a28483229611549fb48c98156082c098c0f902ca224a062c2c1026a486c241914b2302016c0629165048e04c493b89230a6a4a048ff803b056e022c227854b8972225215bc8ad126e2642123c1352436120c8a5823923fd04c6062916502624a2c94041318906452c2319563026a486c241914b230222b449b813113224a02098c0c525164592062c2c100aa04d490d91810906452c0989281048e1a6415b929f250a19bc062927708c6) (ReplayFast.packedGroup 6 0x2686aed93591e6914be1758a03006a14bc4d089a90c6e13547bd463780c21da4336825908b61a5c31b49a980c200d44d48ffd049655c410049a98ed219b412c845b0d2e4ed436149a1806a13348438259134222bc26a91811ee526862e485bf0b6e17149878201286d14be297824b0cf2541c47b88b505d6280c01a84cd1342341c361806109aa3dca4d0c9a1049619e4a8388f7116a00d44d48b1980c2021a4e4c4d51edd26a614883a1053626a4408909a9353424c2db839d0b8a420c22f905d00aa0c8c7d18541061e147472949a1849619e4a8388f7116a23cc45e8291006a57e41d0829b1342015423e82910e73128499a8775100a20343dc93431392415c1848fba8a5f14bc4d487389393395c37e8e589353021413288b39026404239cc52f0522021417583a1053657c46278739100a404239cc6a70b9216dc4278df720221dcc6fa86fd1bda130c27b86870dc114be1758a030a5e22cc39c49a1900a129483e47398d4e08bc09a8f6501561ce2459c52f05d61a9c1488a03006a007400f85b7073a171426a8f65134202ac45988af1176031c25084a51fe20154343847d266a4e143d393d50a81268629782eb0d4e280c7b280ab0e721d5497f48b384aa00d48c0473984aa0a4401a8327163222bc45988bb1242031c2528ff100aa3e4c1b5830d20222014804452f8a5e097c7f6452f85220e8414d85bf0b8a3fb4999941b1f7e403440b8ff90afa154468f42eb8a5e26841258f35200a16dc2e48a030b7e17144e483a1072e0bac163852f04662684125825904aa26a426182cb006a0a6c6378e73094a1ce2739c291020a31aa637cc6f20d219dc4c484a508aa269e4d38943082d31be1488fed2666506c2df84310b8a160c7f88fbf201a12942ab8e729353007400f839d0b8a3ff46378fec934314bc11983a1072e0bac16385b70b7e17242e289c91406007400f839d1352268420595fd049a09247898eff18df1ab4343941b0cd220343c949a193523b9c1d0829b14060bacaf187650dc60a847818989134226aca1495fe93530e841cb82eb0596047450195db009e0e8414d839705d60b1c29795e30b7e17144d495fd049a0924834903728624ccc9e490791f96418c2be855118dd26a61d0839705d6280caed85b70b92013c261804d0eca1b8c29782c7054200d414d85bf0b8a26a479a8989134226ac39d869d260a50da4d4c765046616dc1ce85c5049a09244d484a51e9a3cc479e880d27923d5c2a083231f6f14841878e52935319dc37181971b6e1c1c4d089a7135226ac4a1889f0e76106c10286910d3605141178f9b06923edaaf1c5c90b6e3d5478d8291009e57ba297c2eb140614bcaf155ff87420e5c9828f06abc70e8414d82a1006a578c3b295ff1dce013c7a095db1e6a19dc17393592c034c3c48655ff8eca0a44173890d13464c3c4c482012bfb3fc40278ef6abc717242db8f551e360a4402784c320e212946f6809718d514be1d0839705d60b2c1508a03006a576c297867926b223cc48782e70ed21d9485d8f5521c6133c84780611a0e116440890a89367253c4d955df9f9640dc721c34727a11ce6267905c8a5f00d42e485bf0b6e1714aed90050eca0b9c48888b50e72021a175ce4305d614bc77b83a10536280caef87652bb606740cc8b191162243cafa86d11ec957762fe95be963300d42e485bf0b6e17148c080871eca1ce603084cf286d14be77b82332be2096411686ad1ff90bae72182eb046657c4125824d045a1ab478942eb8a5e0e8414d8a032bbe576c3b2820111e6243cafa82eb2bb60e8414d819d03321ce4aee83e9032e066427981e50c663e2a39ccc7107d2065c0cc84f103c51b4609081148a5f390c1d0829b1406577c3b295db0b6e16fc2e485c5139200d479a8ee70cf2092c9ac88ef126e578c368852f1e711b4637187651e6a19e401a824b26b24c3c4cb88f7116a23bc46781eb003a007c1ce95fd1e9a1ab412f92ff1e7a1ce47a083fb163226343c186690d0a1b447ab831f0616395a58cc69d1e8a133c8c08f2e8e733cf479a81eb003a007c1ce80550d0e3cc418e866906121e0c58c8e3f131a1a6c39c8f5b0fca396aafec6930d7e113c230845b08c63d047a28f4900aa558498192e91e623ccc2a4832700ba4f4aaf1c3a1053606740cc8de51bea0abc79795dd89e60452721c3a10536280caef95db1c863cd4af18233049a08d47a695dd1e71578e33c8765006a4d64479890f28c657d47975463833a0664af14e438b6e1724501804f09860e8414d95df0eca576c0ce819928c6390c10088f3134a243c4c495f52bc63dbaafac2af05cd390e027819d03323fc42528e431bda0abc04b81151ec9518e02787652bea3fc425294631ced57d6119804f049a08d468d84a520d2577480c55dfabb617242db8f55200a57d4afe8f1b009e130c83884a51bda093411a95deabfb57d47aa80350496313c10088f7116a04848c08f80abeb3d5401a8233040223dc45a95f5009e3c6cafdc2330b9216fc2db85c52302021c7c18061099e423aafcc0c70012021aafacf550b9216dcaf7c4c320e257862528d1aabbf40ac85d95dd8d5a08b2a31c4f318d52c96156823f1bc92c56a31820e9407280c1d0829b03360e5c0ce95dd2bb62c5416582c703e600cc0908a06962b576c0cd819d162a57bc59290c92002)))) (q (q (ReplayFast.packedGroup 6 0x13747bb55e181160174af08f32abb32724aec82eb0ee21d8412c85c90b7e16dc2e2960b2c1a50dc941908eac1b00dc591560b9e6a3d14ab3c0612acd57661758771139209644d095d91e9242a49418ff8abb30bac3b884f318d3133c23783a1072e0e741658c5918fa57ac35b92ff26064c342b3835906ee0a5c64c82d318d127264d083a1072e3c344e48f1b2bb2582ca6d846f1dd60b2c15784f318f9582eaec89c91e361d9c4d08f0d08de133c78d83a1072e3bac16582af1d2557664e48f1b13423c347738f0721c63baca6dc19703324dee09089a8a66301b44b950e38156510a4e4cee7139208cc12082571df63bfc358822d026a506cabb82a11dd63c8c77980ab0d2a018c26694451e0d27264e48f03099a3c1c26a94db00ce3baa84bc24d2ad9272677382eb07420a5c77b824d25063c6c37489c90ede3ca24e4c68b096e1ca24d0d09713423b9c77b824d2ada4a0c9878f1b132e3bdc12686732782438a4d0c25913423d049bd933120e241f44e488ad26b65764b04c4cd20b95766a10899320f21fc483a49c98d8627229bdc2592ab5268612c82eb07420a5c9bd8f35007657644d0472f80aa1cba4d0cf350ce64cc49e089a11ea94dee345937b0d16096404788b5133a4cc48029607896e02429bdc03704b20a34ab68345250623cc47b930f0012018445e88b5132e031c36284a10ec21ca4b0386e9211d425e84b82eaa05f4dec35886af205d4dee86f86b5205543b6030843aa12f43b412c937b115e22d4971899d0d8a425c9a9537ba6f643b2b03c4cd099e3d543618f80a6f7096404750eda1da3b9c77f937b28e7093477b537ba8e61a4434a86991e463bec1a492ff05423bdc146956d26f623dc4a19096a8e719c43608997261e51ca876c67104ae43b43608997133a4c3cb0350ed84ae1a4c34b9609115e43b404790e2ac13095c971930f212e1b144ce9607916a023c7739473a4663bda876c08f1e35425e34c86970d2a1a4c33887612c0e425c78d90e3899a3c1a84bc03d2822105c250909721c6133486d50e38d12438c86f947321d9438e34487890fe2438c81996058dd24e1284bd0972c0a426ab03c4051e0e425c84d94112c0b1fc484956038806101424754bf8336065c2db85c502b652fc0ac55ff8d165482af7c6950d81578e35b822d07420e5c98255e1833606642b48184aae31a2c23d9521896e10aaa7dc061049e0232501c80b14052d8e1998b62a86b066c0ce9434a87b13843705429890e007400f8683073a17147dbc76d0dd24f543704e458b6e1dec25b880b0e56280e408884a939b0ccc70546378a9a495a282c7b10a810bae501803507420a6c175850520da18dc78b804d2bb640047d789cd1c8a122c24490b7214a146ca904e45a11639146dbc4511b6d39160948c68939b13344e64dd5899e3dfa4e6c2eb140618dc78b900107420a6c282906d1ea2273491988f3117a00d4aed804d1f5e43246ea83970b6e171426793051efe31bc1578e730a7e103472249cd87420e5c1198235049a409c85b86ad045a11e44e682ca9bab546428d8db798de429231bc2eb140614148368f51006a18dc8004b2384b2579a31bc24b246614be47b88b5011e460422a852e8a0b00d402780552bb6400478b8faf0496141431b90a50e723f6459190b7011e021c22d805f211655848134b23806a1ce47ec84751632422a39cc05d010d18de047918108b214be7bf84cf211514167a8824b115e4c3c9ac956d03fa19f485b9047101a4332175ca0307420a6c175852f0a0a1ce42db804f0b92130c31b82912bc217142db804f009a14fc01a95fd20c63e7c33c81eb0522133482e8b2320d236dc10291ff061e40dc40690749b6f0ff447788f3117a04a426a8f6f0156019c0618c6d0286223a591c6790ed2093434b84571b6d1ce628283a10536280c175852f0c6e0a4401a8f0d164613347838dd5094a57f4781867900aa3bbc7db930f132e1ce47898769049a1a5c22b86be8e7312842db85c5266a1ce42a04dd58a5e0bac50183a1053618dc2828b23099a3c1c7868291006a3754afe8f0300aa3bbc7db93c991e622f49e48e738156031a6eac5c90b6e102c22884c31cd52c8e50182eb0a5e0e8414d86370b9216dc6ea840b094a130c5914dd5889e57f4781867908fa119c7898f070ed2093434b8db7a9f60802591ca0305d614bc1d0829b287a18da282c52f07420a6c50182eb18de3b842c28637052200d42e4818f032e16dc0cc8e7308160fec33b84a509862c8c6db8dd50c5e135473a8eeb0bfa175430c80ab12fe031c45c88bd099a24fc783841b2852223c28285ad0dca1252739c3a10536280c175852f18de18dc14880352bfa3c0c0f580551dde3edc2668f0707fa50a426a8eeb015639caa14c0672793135477553b58492093477f88171e253ede33c8291040208148ff824d061e3bfc789880d1e3d39ce777839d11de23cc44788bd0186050c0a08d1d1a2614cc1914c6f832e066409489a98c5e078231bc0351dce013c0268f412bb63cd431b8f4d135220147ae49a99e623cd47a085b7073a17147ab83230a8a3eda31bc6770ed209344bb930f132e13347a284530d2e1afa297c2eb0a5e18dc4d0c4cd1e8918de2978a03006a18dc7a689a9134211647a488111eb9268601a8061011622bc9878f350cf226824d4c24b1e69) (q (ReplayFast.packedGroup 6 0x589c7a683a1003a07cc14b8ffd2bda0a34b094c6dac4e41a4a31962901860bac3b883a10b6e171463781290a8e428429f8fab0a3632bc16f829718d958ae22890a0ac53030c094962ca8c7589c06196292c56518ab16d6271e9a0e8414b956b1ff9518e1d083970596518ab15c0c3023e065c0cc81e109d20292a31c0c30b9216fca3194ff09bd58a685d83a1072e408c16382ad2bda04a4628562781860bac2e483a10b7e0e5c341877b09161b8435386ad0d560b1ca3184deac4b41a41268ff0ac2f3d341468ffc9e83585c7a056238b9216fc2db85c51e8a0a34a1b56219fd20aac7b2561f9fd257b4a058ffcac3b066c0ce8403009e00cab0dc869109558663a782c6ac2f0a347f8561587420e5c0ce8199022a13741635613833606745748aeb006558461858de6ac1b08fca0b56099e52210c78f536f8b6e1b849b78264ac0f1a0c374876d14061c9aafdc7a50f2552460f988b0a1a322bc971930f21a14df6301937ca8e30c246a152e18b7e171412f92e1100215f2797c397073a4cac23a835891631a0c1ce85c50dd219a440688010f251b46045938127e1141602f933b27e1030e06185051e261b441d08f2f072e133c16594711e9a3dec05590bb055e016c01b80fb118622c48c05471846608fca7f90228da3030c2828f131e9a00dc79790bb05d60e840cd8397033a421c34e86d1058e07cca3890bb210e1a74789803720d211540309490964b390c7ea46d1818614147898f2f21763d340ce8199164a07ccafd906908aa438c3688f7aabf71a747a6803705d6066c0ce947188061a2c25b80331ffa015412595fb28e2428422c9396a8e311eca3855fb9f563ff40308037057a42fa592cf2f0186141485d8f131e9a0e8481182971ffa09a41468b24abeb3ce4815901b21c63da2af0c6830b6e1b8432a880b1022212c3924e459e823d147a49411280e3d5c3f98f5a8a0b0e8414b85051c8a065c0cc84e303c1436e2e485bf09bd391627385049907139c632cc651906319c16a8c9e99070b4c16d8c7098cb319486d8c828a0b0bac3bd85b70e56391442588130a09436e1708c7a9f0b424c86d94271f0914161ce8e45063e0bac282819d03361dec34187290cbe198401980570e5616dc0cb85c5140614f405355d98d3a4e5aab6d1b71e7a40ec81b8fed00c219fc68351b7849609547f650799eb641e47b1900c9c8b0bac3bd872b033a066c34187290cbe19840198505032e1ecc3d880a700ad14163bd86830b6e171425b847d236e109c3958e450a093a061868e80a87b0dd419053c9a53a083a9b7c813101a212a797c2eb0ee24e246348f2f0d060244250943d04664dbc7738ef71e060a34919804127914dbe17586e90ee21a0c39384cd18d24dbc5019561aac2116422a9062aac3417422f9082940716dc50154f3807600dc79a536f85d61a0c04886e90ee21c9c9b7943d04be1384a79543d8d4e50f2a79c2eb0dd21dc434180910e4e4dbc0f986a70b6e0e742e294f310961fe43c9866909ce285aa79c727072e210c3d283f70cd22c845cb82e1176d4dbe35385bf072e16dc61c886910961fcc4314f63849648ca797c2eb271231a40618f4d1e2641a401b8ec51ffa48cc33f88f7116a39fc68386c300c23cba73fc4551cfd3cbe84384dd1ef53b161258ffc9cff13348434dbd80c24dbca104c3987420e5c3af8b4d89aa0b1209ac7f91e51030e17583a1026a030c591829718d12c8e266853308c2116cb0445339e0e114c78140c3826a113c17583a1052e3b14231846108b6030c7a48f351e823d1401d868b096e46dc21384cf1e6214cc7978f5700b60af2061c259073a00dc9fa80c3200a42a4838828d2ada1a2c25b91b7084e23dc7d98533116a436c19195fb161f0c3c6f340c3899e09643b38b2301863fe45878f7696471d9c7f88b0f1edd030e3b384cf04b20e743459571096e015421385330646030c7c98f61161f0a34ab696012be9030e3b383a1072e133c165803704b2065c061828d1eca02ac02d82af1626030473f8b0f16452c4e61c84f31b792c3e0608141169a2d3c44940c38ece00dc12c8f6311764c3c84b8f650156016c15780c3161e2c4c71f814111253d8e01b88af121a1ce4afa82e71ec65584af553f584b217242df85b70b8a50dc84786732ada1d9c34993eda61e265c35e4ec587420a5c09a844f05d60e747738f1b1dee1d9c146824d2ada23cc48795f51dd6133c783845708a63c34781868b2ae212dc02a84271dde14cc78f8323061e3ca43be8e56964722bc04349919f023ecc7ee8991025640ac0b8832725fd2726854947920c5268602d805d1eee4c347b14135939204d43b389a11e6a3d5401d84cd16463d12738cf4118d31a2cb0349a1826a1d9c4e48259134200dca7982590b9216fc2db85c51d8a13346349005068a016c0908f82826b57644e4825913420bac9fa803727da04d47388ec5ac1a3fe2738c3a1052e065c266846f18d2370c73880c109ce3b129f6c69700c2559c0458ff9116a267435f93ed0cd619bc7f8900908f612dca38c533084d4fd612c8f491e6a19cc01d94711e8a1a5c03093f4a8e309642668f550d261afca3895e0a9e7579c09ac2590d7617242df85b70b8a50dc1a2928300be016c02e908f20363dcc7e7813529e60d1c137560fa0ba559c7f8560d84b20d14941805b2152) (ReplayFast.packedGroup 6 0x1a9492b8e919fb201dc9e78f7e9bdb409c29782eb074216fc1cb85c500de01d40388c6f1efe0b148458fd9214a15ec155854f1d2135e62bd8d788a5f14bc78b846108aa00f422f90b721164294175807f1fb2009c00b8e51204e01ec7bf80591b6e205c8234db7847e0aac19891812702082a297c2eb00ea36dc84542eb85d6049c29790b71de641b43388e95211613348648ded006a012c78b900108c2094c791841709423b9a791cef320da4b8c4cb94789bdb14bc85b8e95211613348648693080a3bcc8368671032e06740738e51099e0a0c8138f7f2002019415c8049047637b2779c05309724e7274ac52f216e3b9c25c906d08a63b9c25c906d094214bc85b8e952a363c5a74ac6710d2e00f474a84169dcf0e840cb829901d93a56030893b26b65512297c52f1d2a3c5a297c2eb251641b401e852f1dce409c11f8fb7204e08fc945906d0742066c1cb839d033a101426784cd1efe432416782b91c022bb422f8033214a014440590011f5e4334191830f1bf53b9e29783a1072e1ab411693050a5e0bac945906d211611540938c590b03092c800452f85d64a2c836803d04663b9c7d790010cfe1604813825f208e14bca7c458185d63b9c7d7900104664a2c836805f1de6160449d893727e257a48644581a51641b433f803d0b0242947918fb7a1161154a0b4f2388ea1ce47ec4ef38cfe00f445792e3261e160410190a5061e202c8664ee78742014414c8197033a555a770c1250096028274ac3a1032e06740618299024a012c0734e51833606740f980810065391e33f80491c834dfc9ac4deda7924d620f6c1ed117e24dc107820b01f219040b2888e9b77180c0de4c81a11e3f748159257215131b62f083bb107d2c3e94a83ee927f1184231906291870204a7f48b98336065c9ff4593ac163d3223dd0972c020b9a172c62f03c504d606182e51dd601e409a95f100b23c5c7738efb1dee0804477893718d904d623d80c305ca3bac03d80791df601dc1d083970b263c6c16382ad026a22e22c9c47b01860b9477580791df6164c11e88b11dfd164e23d80c305ca3bac45880771de601e477d807b1e0e3bfc19894d51206253c352805927ca10f4227854f0b263c32458c025004e1a9c45845938d060094013839d0b8a1a9c7db447b81860b9477580791df63b9c23d82ad0b2511ee775847b1e2522e67798efb1e0e16fc1cb839d0b8a3c8c1af85830aae128e19d8e8888f701e477d824100b201ec78386a5041e23fc487893f05ce1d9c2c942e581860b947838081072e03cc1d082c51df60aac23d8ee7127e0a5c2514533a6220522251d5f11bc911ee251847b05ca3c1c11980c301023bec155807f1de60e5c07983a1058a3b9c05580590a663bfc400837b052e3c8c19d8e408a670aac77983312941128e49f8ee688f708cc06182e51e0e020477d8ee701560164789869926f10b9623d88c305ca0abc78d88b91e1a10c41fe8ee70156030c03e8ef31dce016400b85c9074216dc1ce82971dee0a3402084a31dde14cc77f826f12463c0c40596071e3e0c7c78b84c30616129472845338466066c0cb825f02b63c4c28985350a66546478144a380820a340f582330256223c477909703fa3c4c12f8efe88f7030c461807d1de622e478683fd1dce02ac77080590742063c0cb8199052e3bdc0f5828d00824ed4317847b1be6313c6d98dcb1e0617f42ea8619246625fc47784e7111e37b409784a30b5911ee77380c3002e0e840cb839d2ae211eca00940505363c5c7778f1f05223bdc19193b5161d24460cb819903c10b9645c8f0d0c5e10c407985c9032e16fc0cc81e307d2137c06180591dce02ac07d88c5122222e4786801707420b94ab88c811e260a5cb034c8188621a5c299944485cb3b9c78b829105ca4ed477b494b894a39ca461c4311dce02ac07980c300b2066477d808305561a9499780fb064e230c0c3894b27f122e606195211df601f4779854f0b0a16fc2e284310af63b9c1d08c81055e3c6c6dd80c300fa3b9c02c83a1052e3bdc14688b89903030ca908efb00fa3bcc2a785850b7e1714218857b1dce02ac079805907420e5c6408217044a0b2c723877101f6230c4a5843d086e1a5c2278f131cdf1a0c3704e478a9e3b9c1d08dbb85363c5c1488d1e927f0a3477b48b998d23c0c2288ef30a9e16142df85c5086215ec73788b928b2123a45cc4a1096e3c0c02184511ce622e445e935b127e520c21d4c81832e16142df85c50862030c03e857b1de6153c6dd8c811dce0e842738e95052e03047235521840e57c406186a51dce02ac02c9378a8c71f642bc49a9832e06644d452578a9e495a636d3f10b27135478d40c3818631b41758c5b0b26026ca314f619ec2133c7d14c6d85d6030c6368c5b0b26025ca31c197072e06640ef81e10c663cc61c183f69a0b3cc4682845308ba420a798d05d20d2115c8314d05ac56421a636d52b0185316e345804f08fe54822c9c5930742030cb09829718b60134637812918da55ac7984c6d8b8a16dc026853f19ee3d041468f490a36341262dc04d010a16dc2e295fd1f2631bc0948ff90a7e146c62d45938186584c0268c6d2c4e065c0cc824d2c4a3e4ca318c6f02523fe40f086150b25518eaf695e328c5584e061809d0252030aa31c24d2c4a114c7fa4c6d8186518cb0e8c6ca8c7))) (q (ReplayFast.packedGroup 6 0x116c4bd43458b260d140ae45938b7e0e5c1ce85c50f26210c43143458dd221743b7875e81f3190c061805903da06dc1d0839703324e24a7988b9011622bc456930f26b6271c1fe859305420b1411082cb00fa085c07c8ffd1e9a3dec7ea81eb1a0e0a3405588930c6a372c0b3843a81f30ff4061805903da53cc04588ad117e4d6c9c4869708760d147b28f351f7e02ac07c816702d62bd44474345818601640f68697036e0d14aa78e70938f421cb1189771fe9164e2c981ed29e606dc32188b92bce030c0428269043e01f402c81ed29e606dc32188b9011622b49ad88af261e00947fe8f4d1ef63f549198d0721c625e4834867d2176430c491d4b7217d22e69c480c3002e22e48438f4508c2417463493f49173116c22c8455214255c483445938c86164c86d48b39eca509c80245938c8606dc9c48c690ee207b42c98c511bca588c7a0845509da38022c9d389032e22cc45c85931bea36d406084e71c6d22e616a8cf69167313c16a8c608c870214061808104d20e5c03d83a1058a016400b81ed036e1334233864320463fa479c88b32031119e23395fe8c87030c02c8643217640147aa9071116711841a24643a9e64e24061805927e2240c45a808b0c860ae46f28f4108c2585a458d023205651e480c46439ef611847b74581a5da20fa23fd2d9107d07b60db847f03da096476241ed88fe07b4a398f128a5f1384392447f83da11fc77b82491dfe204c794447f849622cc8db44378a3a0c346a342eb8d16100c7fc846303e617240cd85bf0b6e17140ce80551ca200cca1b807d0d2e3efc2a7947d129a25b417584b7085d0bae289859083db07b4119848b2a6d07b621b81ed208608cc175823d204510de0f6823305d6095c120901485d701cc1754417897a4e720f6c5c90b7e07b420b806f00e601d40388fc304823f5445884de882f08cc175d373018507b60f682c1802e012c06142b18336067432f8661006507b60948c5b02c608cc2df85b70b8a029404e8489091611cc039857b297e14fc158824120d23eac84381ed21410ac62e285b70a7e16fc0b1857b203e406c80c8f9703db153c28d8d8c836f07b480081b71e2e122c85b824d03da06dc78b84732116122c85b82b120da400433f844f05824b8c4cb93c0858307b40db8f1709124294158906d200219fc024844f0336065c20c95270a263ebc026815a836f0ac48369001009207b422781b721160b0424390b70d2e094c9cb42c1856241b40f6844f05d622bc97188ad26b606dc8458085214a0b0424742eb836e422c03082b120da400402481ed089e092c04642c1a822508486687f321a506de158906d200201240f6844f08e242dc12982eb011a0b047d7900103da11c485b8253056241b433f8049089e065c86841b5836a06dc9e642c1a00207b423890b704a611bc85282b120da113c16082eb80b63752158c2b11ea2049c77942b183da11fc78b847d216e09640f6847f1e2e00dc233908b00c211f485b8697089e4dc20f6c2eb002e105c83682b1086e409c0f68f7f00f601bc03b908b1e2e3f6422d8459216e42949458687124650147a894471f5e433401b85130256400411c867d061e54120f6c437204e0ac420b906d05d60e841cb839d01e607b47ec807100fe3c5c845845b08b242dc852928b124650147d790cd20020a74191830f058a0aacaed8e3e83db07b42978f1700764002297c1ed0a5e04947a88041200114be1758075211607b40b1841720da005c2df85c51de63d4401f8faf117214ba0f6c58102c60bac2df85c503da01d4637908b0a5f42942bd94bc83db105c83685811de63d44055852f0466058c0798437204e0bac02c8f170106271c456864303d9271e1758059010d16062978233086e409c20b906d05d601640498f170b023d44361c0ab055607b44e34581a51609a2297c5810a5d190e15c8dec8b0303cc21b902707420e5c162823f05563144093829b2bb6379221bc2b1082e41b41758059010201cc8458f1708b6116485b90a52516248ca028f511f5e433401b82bd20010ac617581990b02329478b82b100f2020403e8f7f21163f6450a81271ea200dc36180ab115e22b49ad8ce707fa016421b88930c864e5a21bc167086d285617582b10102422c1fe807d1fb201e47bf8ca51e2e160420b906d00b206647798f51006e1b0c0558c47142a3164457821b1126059464a42b1994a3c5c20b906d05d60ac47bf812100f601dc7798fd91ea200dc74a42b1a04e329478b8581082e41b41758ee71fb201fc84586a505623bcc7a88037272d0ac609382b11ea13b9e0799027194a3c5c2c082eb00b2058c0418ee7024e3d4415580370d8602ac0f688ac9dcf329478b8581082e41b417580591de63d44a998ded899a4322652c2eb0b7e171403a8071025231bc8458fd9214a15ec2a78ca48b0308cc2c0852faa6e3c5a20bc2eb1bda01cc78b858105d637b40398f17007a14bc02c80170742065c0ce808b115e4b8c9878ee70c6a105c250900105324d6407795da9dcf0bac6f68081211614bc039954f1e2d3a4609384c29bdb14bc1758059204e37b478b803d047e3b9c84586a51d223a568138f1721163a54852816329b6020a773d0271bda3c5c11f803d0a5e0bac02c83a1072e01ec03f8f7f058a3f64155808b18fa22b409381ed01563d4274ac23f00b2) (q (ReplayFast.packedGroup 6 0x164e0f681b701164e5c45786350d424b8c98793591fe2164c7c94487890e03e40db808f03da1e2400b80c300a6406480d8455006a1b46aec902a890f03e400b80c300a6023c0f681b7040e017c24395610f121b44af5885d115a24dc9f8820f0d4a423a42ec03501191e263bd801701861ba43538c390eba0d12243c207036e023c042801701861dec25e8487056e5782368c3a1072e0b1c061819d0332046c08a40f9811e02140db80f9040e05021a2c01d003e1a0c2db86e90eda19a43af834508171c94071872681f3023c3558431002e030c0288053036e07b41d083970b6e0e742e280f908161dec23884cd260a39bc974825f063a3cbc29f87890da23fc4a3890368f13005c06180511ec23ecc157812718f91b4647c90631ff240fc321c67f22c911d633f94f888df30840a28c168817023c04281b702831aac00b819b0b7e17140cc877b08e24c9c737826510020dec40b81830af903e604786ab010a06dc22780f908be050480f877b1cde0ade40b82648283117c0478017089e1aac0618051036e0e841cb839d0ef6133426793051cde4ba412f831d1e5e3ddc7fc8fa7215240fc15783091a5103e600b80c300a6406400b80c300a63fc40288f9f011e113c956803503da0e841cb80f925c2133c98290371ede4ba41849181064e55d207cc4751f96017415e880b20e9023e04281ed036e0e840cb839701f2023c2278971056e116c230893f097a41742058017006a01445918f9f1fe241c426782cb0ce61d9c7b7805b055e2c4c0438505115e22b480c930f119e1adc98192e904064c342a48327028205c47e5440b880a07b40db8197033a394420b80ef2032046c14186991ede3fc44c3803b253a25da15bc08f01f206dc227897103da41a415b82eb824e105a15bc45f21421154843803d089e0e841cb801700a239fc7d590bb099e3dec165805b010e14144569023119e1adc98192e9261a152419393d31fa9023e0478ffd01f2102c047902303da017c15b9069007a022c457930f25c602140cb867f05d609a420c820300a23eac0a28cbe8817023c07c82b720d207b40cc846f080a39440288fab1ffa19fc8b2840b20860174592440b811e03e415b906908de10147288ffd0cfe01442058faa88df421c7fe8061056e41a417580511f5619fc030840b807a07b40459165115e410c97182472a4e42fc40790a085d70adc834867f007a07b40cb819d0116391c457828325c6555407742b783da06dc0cd8197033a100c02984c101de4e741418ffd00760adc81181f31ca200cc843805900f201f40458f7b1faa22bc456930f26b64d64a1389790cfa42ec861902f12450ade01d805f011622bc456930f126e4d6431a898702363dea047c0f9036e0bac047803d00761afc7f8408f85d6133407c82eb011e10140f682b71ca2014c02890710ece190a15bc0f905d6023c15b81ed036e1afc80c846f00be102c04546bf8d165572205d5eb0da10ade0db81ed002e0164040807b08ce022c80c82b71edd023e17580f903da06dc0cb819d0816023c35f801700b201ec25e84cd01de0a0c0458e472c421b4235fc2eb099a023c338840b05d603e40f6846f2bd61afc02d808b0da322b445a8937133a53dc45846bf9ed21afc02f897288df046cb0a408f81f20bac2028e5100a207b4aad808f28f213347d9408f83da0bac07c955b011e22bc45692e3126e233c49c84cd080a3944028808507420e5c36882cb11864ba413783470d6e2684040840b28f227244c8846f0a924c0a368c0f328f21afe2e485bf0b6e17142678f828c8706647f88f9f0ce641c434986bf132e267498788b526aa1ce4aef4593848e401480690090dd21e24344938485d703e42c986d1006a00f401d80390c8607b40db84bd10ba3fc47c9868b085e55c429d8ff905d64024b0f937513251b4636889c703da06dc0cb819d097a105c08d80ef1ee60a0c02d8ff5011623c44bb46d1836e1ba44ec84bd0da1276600b81ed0b9216fc2db85c50506035c4ec930f12ee271ca1b49d9858622bc04542c3833a0664030805f00b6406c7b982c302291b46028805303da066436888af0116018402f805d20ba3e8c7fa901b1f9e19c48b28e4320751b460f681b7261e1b447cf960f1fe21d8433982030e520c3c34490748da34b8c0f68671138e3e8c7fa9165048e24e481d9093101e420a2c9c0f903da164c0f986d1138e423c349876713b2556ca3c49d983da066c0ce905d0806014c019864300b255924e3c1ed2bcd22e614180ee90bb12f40cb819d1eca046c07446d183e607b40cd819d006a000c01e803b200a1d9c32194431eca01e401984032c1d190e2e485bf0b6e1714a1b45938b261a6407c81ed0c86423c3688035272d1b46321805f03da06dc20b811b1f02401401d82b70115190e34c805f03da4dda2c9c1ed203640ac3b395671fd103e60f681b70186005c02c864301f201e403b885d11721b442c98f3920363f0c01b8697011622b445a935b133a51f44589571203d164e0f680c301f201e442e81b70c8622e4368807700b21a644e380371e8a3ccc2c98f55266227643378f3d0fee3d5a4e3c0c300b207b404588ad126e53dc15680c300b207b434c807900ee423c7ee8c8112f6276486f880320951b4606180591e9a408c85d80370da1217626a80f88b273d347998f391eb6) (ReplayFast.packedGroup 6 0xf8c3a6886089631f5ca11448787ca51aa23ec497096a172a23cc4b1097e172a239c03d0ce22792238c11927cd11b601d867313c910e628e830f0291105e02f94f6868b11cc77042eba5c64c3ca4c42e580aa5372161d1c70c1211e4343846d294e17a4283946c85831a1c235951d0102511c95682b78bd2125ca1542b18d5a0984a4b84fb0dc1091612294b483db01c498e41b7a8fa4ff44a3418d861e080a0a0c521061e384209ac331042103e603b818c811f0adc243808f01f23c3409a81ed036e0e840cb8397097a050416282cb05623c4c1608f07080a394435f803500a23c0c59182e51dde3bdc076851b05065462160c08f01f20ac478981b7090e3c3409a84570d2e0bac02982c2856306dc15b83a1072e050416587710dd2023c07c8135097a121c78681ed0d064a2c26694590e4a3bdc7818f070506012422895190a3258220a0c2c1056e121c04780f9026a06dc0a082b10d5a105c1a282ea882f1ab4116825f026a3bac2e485bf1e360abc79484df1dfe4a2c7818f0d0b6e0e742e284051ca201444028eef0a7e0c7478f851b1d010ac60a0808f01f20adc2438f0d026a07b40db8f1305623c6c3b38693082e3c1c2028e510d7e01447818eef08ba50ca20bc5c90b7e5642158c08f01f23c4c0a082c1026a06dc25e82b71dd6121c78681ed0b7e0e5c37484cd0d621dc43af8f07045a4bfc03384570d2e10e44a7899d13263c7c3448725108609bc1a4886282830b0404780f9056e3bac2438f0d03da06dc77d806502823c1c1588f1308ae4e0a158c08f01f206dc2438f0d05820adc7758efb00ca0504783813503da4a2c78184512705050677d8135097a1afc2668f031e360ac4789847102810ac6338845d12e5050634186ab0ef60504158936f0e490b0607c808f026a06dc00b82ea856f0adc243808f01f23c3409a81ed036e065c25e8417099e3bcc076803500a23c1c78182831dde3bdc228953c856f023c07c8119026903e609482c1036e03e415b80c281f303e40f68095183503e62438643018603e403a81b7184e316c68240f98c86030c0db847d00ea03e2321c2c1056e06da123c67f0092091a2bac0dd0e49121e0478c6f026a049c4d442c39e060b0c172c08f024e04d2123c247061e4d32161c671036e12f40f6819701da0a0c77b8131261e265c36042b7824a105a098c0490cfe4d6207cc5c90b7e01bc26f4091833606745768af10065023e0db808f0ef606dc04880f90262023c24382b70d5a113c34183970dc2097c40882e4856f06dc047809101f204c4243844f0d060214161876d0d4e0adc37042c3836e024407c8131011e0b0c243c1fd2ac10b0e098819703324dec86d4131880a024472881b7011e03e40fe81312032117c80f8811206504c60f6808f01f210140488e510262030c03f807b036e0e5c1d082c5058607f42ba86830d56113c3bd84870dc2016404286430da20e0c9c4936f19061caa368c6d108be141483846d19fa236dc81f4643872e204440b82e587ee065c0cc82e4890f3da42828f80826306dc04882ea81f302440db808f03da0e840cd8397033a15d407c84051ca211c426782c5099a57ac5a4803300b201fc175839707420b14af58b4716960e7404588af115a24dc45f848727e23ce47b48fc3206604c440983551d0d121e2e485bf0b6e17147aa902b1f0623247ee40f98b7e121c2db85c90b8a06dc047809103fa417407c8f450aea07b40618059011622bc9878f63286d03e60f681b7082e046c7b9805b1fea00ec04588af25c6065c0ce8e4701f25522161c0250d56101434186e90eda1d7c1618668890f024404781b7090e15d601d803d03fa3fc2243c0610122023c0f681b7032e0674243857503fa12f420b811b01de0a0c04588ad26b622cc7238f6f284e41c22bac487036e023c34186e90eda15d42c9c4bd0e4915d60488487036e049c0cb819d01d21c8c073452f804e4e4a243c1b7011e15d424380c3004a1a0c35380270dd219a43b6839d0b8a14bc3c987a527121c9a297c0250d061a9c01386e90eda16dc3fc815d0a5d04c60558130890f01840f6808b115a4d6c24393970c6a1a747aa8d07116515d60db808f018611f403081ed011622b449b80910d061dec0fe84870aea1ab4030808b115a4d6c45988af261e4b8c21886e104be55b4aa38f8510161fcc7229079246636f48314575886257d4af590d4890f030c03c960d0da111f601280270d060e841cb86e90eda1a9c33486e105861d7c26a821705890b0e2df8397073a17143e88863100a1e4a0fec47d2bfd03e625088b88123005c061805100a600d404781ed036e0e841cb80f9090e1ab404881fd05860b2c116825f0b26018432187890aea023423a88ad26b622ca2bad0710aea3dba3c4c0170186014401a95d91f65190eaec904a88eb4dfc23a4593a0ba3e8c7fa864320750b0e0db808f090e1ab400b80c3032e0e5c0cc81190ef607840ef84e90c6639bc12f83f683fb005c0618053089e55843bd84bd14061cac06b862f09fd024604784870d5a03e400b80c300a606dca149561036e023c24386ad002e030c07c801f0d0612f404880d705860a0ca48805100a600d40f6885d115e4c3c2c98f9f1fe207f481b4593836e023c2438017018603e400f8683097a024406b82c305061cc40288053006a07b42c98e471fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0ba8f4aa77701bc03982c4a76b1844958539d905622e407886130d5e3e7a94dd29b07ed0c5e41585f318a256d418d831728ea06c2852d4c9214a02729cbc42f00a60a5a9c9c3d510fe0fda9c1c547009a008c0ad53818d621d7a9bfc0d101694dee12a8259047e48229bcc7312b314dde1dd92a497ff14343e987a917fd3da6ac28f690cd1408e1e88603204656629bad149049a44329b8c1a9052d434e1e890d2a6df0bd41aa534d8b6206c2368c3bb0bc21b42420c9e110814cf64ea89e313b14cde025809ca65f3e8ca6b532d9e02095c78a531d8b5e16cc26f5311892e137a986c5c709bd4c261288e42a607201418f52f98d52219a845d08b222d3bce2f68ef2a5db0e9c2e380b4a5c3006408a52df8a22172a94ec51d0a65190e307876d0c862192948c60107a227640b59022a513483c88b824f23b54a0e0388188a4af012c14b50d384ee0b1496280f30e62434c6dd51b7803606228b2c073045d44461378267220301cc9d550e380e653c286fc113274d436e02494fca1ab514419250d3a5225662868c7db1171433628c9226a19317fc63450c3a7a2532285fc27720951c5638a8e70a0970f8482550bb81be0a5a85bc7e102fe0d62854c39b06393cce2f68f32a14b01bca6b506d8c120f7c3f6906ca143522caaf92e904525674849c07d291d423e11592e9045201f42bf508ba21a08ec8a4508787ca21c47ee504785ea4014954882f208d420e9c687a0939f184c1f289cea0f30bdc099831ca0eb0e6c1915071875e20f2836c74b10cd41a63d9906390f6314282ec2770e320a62825c74f25f1215638c887b11650ace1598854a08f0bd495483db10623b9a821c6af0fdd3b16762831ca07f1c6c14f503b84fe3da27cfd2b102b9273e4e78f9f1e7140de42183249fbb1d2c7ee502f8e2e2132815c6df1045409e221857ea0474a440dd501f942a44440dd501b8b6217042614f6583ee3d92800c3c520014066acc93091b753dce3ae8f72a01b0e4c18e5009906209ec1d350058f6e0c7a800c9d513c23ff64d48f169ff301bc0504ff58fb63e4a3f5c0e50fd53fc63db83249fbb183c4324fd990e24cb27d1c10f1f453f5636d8266871f178441f433f85da235a159c38f05660cfa7e8c11128fd3f3e0cd82f7254d3f0e2f083bb1f86068a7c0c10d1f013f2e0a880e09f874b0c9504fb78bda4ac27d9c07d04593ebe96f87069eef052c0a880329ec70f7c17a86d910e23ddc99687db1ec64d2439f874511720d5c1ac852f270a00c40c24fab87360a5a7d3c15503d13e8e0848032939f4ea44e78079090d39be2ce8e6e9f3f120c4e7807d03913e4e30788629f0b0e6c1d08f5a9f070e6c18f4f81820e00ca7bfc4072bed3dee25b848e97ff0be43c94b3396662cd43344bfd97fa2ffc3344e758dfe39d27bbc2f90f524cf27b9c3e325e53dbe3ec93369ed312743784f6585ee00ca7b1c7b710351fae2f881b08fcb1fac3f24f61842e0434164449b858e3d5c16542818932126c1404f5ba57a53841d34f5780f208ba7aac1a9053d3d4617c83a69e9b3b141914f4ba5624e627a4c053085d3d1601481888f1b1e343344f4180e608a279ec0e503d13ce630983e510cd3cd62ec86ff107d3cce0aa81b08eb31d6433447e58fca19a2797c87125d53c8e13d95409e3f1f6ca374f1b877e4ad278bc8a907dd3c4e30081bc9dff039414d4efb87ba0e9a77bc16b0c0206ea779c15501ca06c2777c6fd2b293bae2d08155083a150a773c6690fbe088c1ab4ec587360a723efc7d50fbe19a274ac1a906393a063a087470cd139fe17a94ec9ce309dc14c4e6f887e15fa728c7430e9219a2683c24b1a0d0af602282bc918f20a44634439808a10e2158c48b056106de35281b68a0b08fc2824db780be36da723c3af2ba5391622c94fa9b7b11646de4e438cfe545271fc0652a65091622e824496271ee458949c78d1a271a634c3cf2af915762fc855c858331a416047398cde57ba0c6c67d031900e601c87389c6f118ca7a4e11849a4a0a6f6c0492a31375602395269b970194a5442f383e20bca448c1ef112109d60f7827492130ffc484449587fe12525a4c3b7169128563018a1493b30f2c4ec478987761e223b6c60f0ed90d1603a83449b6b0124aa44d4780da4352682c5f32ba132962ec9580992b117ca084c8380aa52b2640c241281531be3b2869d0e770abc371873a934318444d042e58d1a0b92634c4051ca131462f9884a989f1214a534c4781024c0a61cc3d12526278c3018a1503761f140b1857c9697174430e4b498bbe575a5a3c971052d2c9631984fe9647054c0d84b1385ea0554a1e4af58c06275494989e3037a2bc61579598942b0f4442b4a038776178446d9297034653a495049e5842a4eea4ecc5ff2511272630383df10c5271e21385f12b8126a6301929313c606ec19a885693430f8408981c8932317ec30d49798bf2175430d49738e9a21c4078493f9e963d242e5493982fe52aa299c0ab007e14ca491c5fd10521874463897f0e624a4c9d380f3037923e630d88cfa672215a2aec5870ab923261ed91009173184c1f2886291671ecc42448b18e9603c2056c2c7059602b4a5748ad87022176990831e8f1317840d2476d8eae1f5c42f46d1834a238c4f0883e8d7f1c8c42646438ea219a22e4c61503cd16fe45581bc897f) (q (ReplayFast.packedGroup 6 0x4b060eb8c2e9b5b1a243944d4b9b5a352c6cf8c2f2582594613b9575824e0a5a6a5cd4b1a114b0616c8d369b5b367c6a58d0905be34821c7c3bb11b64a5c3c4838f016e23826a5cf311a95365e63492c11ddd352e1c18d4a9b1f07446774d4bab2a30bc6c78d4b1b460fdc1ea81d103ae367c6d68cef1b2e1afc69b8d5d05de20a41fb83bd19a636141d995b70bbe55d40d188d92526235c1528dba9b2f348416a8d369b1f367c6a581d107ee0f546d18da119de180c6c78c691a6d363e1da8399072e279c4f5929711d635747778ca51dee365c6c7564f842a0414162564da58220fa7cfc1970be63e7a23ac03d08e9592e0d495b8a5c301bc970809eac930dec10a949d1191591e03e92feac870d3c1d340f9ac8603e27f8c3811fe159161f28197105a4af4078478f87ca43441668188869f0d3c3c756438052008c08a478da5621e342e556418e3e1ebc424478f82721e3c17f43418f8a0bbc1e483409b5b06440c98dacac7f17ac29e563d8b624f12b1dc6890f8527a60b589e8964717b406f8b2282e70f2c0b95575aaea334ab1cc60d27dd58de1ed954e830b1f840c255e187a65782b1ac2ef062558ce07992beac63182461c562f81ca0a5ab16c17f1341020e0be8447010558ae1d7883eac531f4c2868578ac4f1f4c3ee9584ac4b17b4a15433d85460cf29b0c6b326c1588e13983b11131588638d8efeac3f1224a2854f78b06168a966c64b27e94afe30494f69dbb0f4caf14ed78b3a4b3276ac4970ac939ee13088209cf303cc95f4e759cea3b5c73d87011db939d673c86fd1ce939e676a8e78aa8b1e944255295a52a54823dac7b52a890c4e1d983130bb5587601580250229575e3ec95d691c31bcc14f486785de23823f2c60f0cd21f943ab8866ac37038c14b4f3187b221d479847918f22143c17f561786c65482aa4c3d52a91585617e8356ac2708541ed90d2ac1f08541ed92c4ac1b1fecb06491b85de246ab06c8070f25582eafa8858ac130f8408995cca847508c132491b86c6246ab03c40d08c9580694989e32031216e05b82968bff1cc442941738bfe216a0b7c173001605baab3c4d50f014a9695292a1027e559aaffc8db0bb557f62ed92c3194957de30695d6abeb0eec4f389ed2bdb245478b55eb83e6099aaf4c4d529ad578e43f95e186f20fdaadbc5eb2b6d577e43f8f308627051418955db81c60a7aaecc8871e61574e325875e9b2f574c6cb55d78b324fbaae9c2b71b09574615989d4ab470cec50a447988f214f29d2c5ef2b454afe0b187c50e624afa144c289274957061ea8f30ab471c74acbc7af108d51062f7884d10961c3438e9440ab2b0f4c1bb83f6ab0f1aac33455818f62211aabec86921a155d60a28d8eaae31b7c136556d87b608541bb956d11d627ac50a95990f8a1cc4ad1556d86ee0f443018dbb037603cc0b189e593ca2322ab5c87510c5559e3ca93e49feb0f7c7fa49e587362792a8ac3df0fb621d47c9491587765452188c8d911ba235c48a8310aacb21d497549e987961f244f489d8aac70884162434d869a0b12aadc2fb074d555e17e95558f4e4e6aaa7d29313c6407c1cd9018aa9309dc4db89e711ce4062aa2c4210d1d54f695291e5061e4a82a99c7b51045176e1d985db028a068aa93c9312a430efc1f749b78776178446d9297136d40661e890189def0f2477b49b78f1226dc41f551d84ee51fe1f0947eaa33236c0d1523184a648c2a8ac8db252e4a94300c30d25410d060b586010682558c0dd52d184e2235a189d2d1062554163da8668908317841dd88410f1153fe126824b223d53f620484030a7953ee028831c8f471f7422286b88f3f1e8c31c879e8eb31d4c3ac51b7a9d246dc07554f98ce6080aa7bc4df087e13fa112c225036153d637584dea9e74d2c18e54f1809a0992a76c3d507ed53a6010801701d526a61e589a911b1538630183d1037553763df85eb109d536e1e889a89b770f446dd4ed58e0a3b52a5fc613022626843ae946f297b4c4427089b481a709f40699452a96b044ca5a54b78e6203cc16454b58e9e0b22a57c41d25dd52b60bd9586a9571a243934225a94e05440a58f812b8a0b241128032a95309f4acb54a783ea07cc16354739fa251caa50c49d28554db6acc83d10c064db2a4cc2190cd1524610c82c890b71f2442d4ee785ea1edc3d48ee6a82720c4a09548b8eaa1d6c334537993c64de441483c903264a4c4f18dbb28d603cc46b82710595520e0bd8175006551fe08989a128eb510c03e82c4a8e70b24ae28221006551c62f493e4a8d70f2c3018a15066e06eaa2cc3d5110e0fda7a8c82f1ea151160288324a8870b2c16286b1045d4e763d9961a81e317cc0cb95b5273a1ba4078543d8f6621a46284fcb8be23f2a99bc547266e06c2a19c50f0b9550a63049310a8471b7c04f50b787ba42da5e2cbc5179200caa0bc7b927614ffe3dc85ed27fd50464ea883ea03f180c1e8929313c6407aa05c7c50b05501603f81889df70bd477d5401840e09929ffc15527c90e464758390a7fb0a2c44c53f98b56129a9fac26704de01cc97f428185020e9a9f3c3f707ae0782159c3c713c6245c15988d6a7cb166494c53cf80de02729e6c60d03914a8e3ed835891c74a8c950484191c621027eec3d910ee3f729e4c61325614be635392f89e974acc1f741c38386) (ReplayFast.packedGroup 6 0x1e6491791fb07d20124a8582029c77075c0ad4e398ff21ffc3f988010da61b3c34186870daa5ba4b7883e90cd638c471e8e3b24a65bd471c840f23f649f491787992dd95bd67188e3d1c76494c25085132de747ec93e922f0092551c96bd2d7083538ee2c6858b1c725b9c71d56f19a16340c37e83e92ddf4a1c91a920124b20c2c02496edaa16551ab75d2790a3249629c6d38d0f3d5ba636a87f30d061fe44248d0cadcf17a494f56e5a3ea11448f648839106212a94cc5e30b2a4a62b71c5e10c2e4b649505477abaa1c944189476adc317ec1d783c50c3a25fc4c0898b13c64a5c4549583107a0fbc3e2879506c2207ab6fc87f25c95b763d9884ea88321a4a2056db910240bab6cc87f2b6d21861f18860adaf21ecac056d58baa305ab69c70d2a811eee38e87bb109d166e2cd81e08a4f32943cc8526ada30ecc0d156cf87aa0b2c9d3827f0e595b361e788f89ec70dd47b156cb87023f52979c3e125e511b6129846c9dd71ee47754e45807639120c6c045031952a608594a8a0771d5481d48fb80da23ea491c3d1124506d60c981b4815b529c0565573875e55caaddc6032b7554060b19500a9df01dca7753d58d964f522c0c5d30b015b267bb8f6506455b1e6b2858d1ad13d2e1d68f4a80af13cc02b56c5a21e291a57ac3c115e955462fd95510c355a462b496909a03163468056c3aaa60c72b60c3b910795afe2e985d515715af61db81a4ad770ef41d34dd18bf617f46e856b5a002563ab4fc58b0b1a2f6a7a5cf4b034937762fd85fd0bf23772626c5fb0bfa3132961d2c32b1d4a3e46d8a030f120e6c947569b8c1215eab48c07f0899526681d9498a5ef4bdc30e568f8d6e19a298fc9810c39015e02b931eacd30f444634f4989823d227a6d69b184d32b6b4f8c26844b4c042bc40578eee1df41128057100e205442e4c5d9356537a213d11908a6446a02bc22518ba015c3dc877d10b9015e62e822500ae18443bf826f217e13ac44384e51efe109c3be96a9267e3d3426f85c12cd25aec62c858d0b1632b2b34cbff0af21f747b44f4d80ae08942758c5d217e1dfc7a6533f8f6e1a3a7a6c26f2d62443c60d4c5d844a13944048c5d0efa59a40aa933e98bb204c1c08809044a42fc275888709ca1df42148c5d2d1e5aea214cf4d0851317602b8225217e13acb58877d2d52204c1ba83811012221c3088f7f10e231745ff84450d1e3da6334827b1ed13176b4785a52d2225fc4f18c630bf65ad462e8c54ad773164b5cd2492d4b44a4b52913cad235a4489e824122253b162e085b30a8137a66f489ea919f233c30e42259d8a0894ac65551aaa225fab5bc61b25ba156ab4ac5fb2b053b16762861100ae1ddc443822503320b4482582c913420f84ae695c507360e8c03e969506395ad6ac188571c360f1c6ff56b387260c7ab58d2e91272311a9cad39509bd08961fa96670eee089262ec7c918b9089640a87fd06ea0e04443861100ae3dfc27296b309be17042d9849f0af25ac416889a107c246dc1129576ad67513cb58c2c905a15abe2e885cf1b015ab62f9884ead570f14463531f8c2a4c7ab4cc39b05ea126aa59c50b29651eb617c87ac9df7066477d568fad3e316202bc8870c2a015c0f3532da65a095412c904480af1394443968f0efa1dfcb55810f04de042430a81e900ae5a647b2829f08e20c72b4cc1bf038a043c0899699221e2802b55c809053e11c499f42e9855a0ba2b51c5fb0c39497e1d681a4a4935a8c924845524bd5aa60fa8298ad4f5a8c89496a588a644cab51c45b08c248f2b50c5d30b9e2f9ab4fc58d18555a76a2293acad37162c616568fad1e1b6c1c0826eacb33ddc7b29658ad1f221cb475699ab3a538ca9f4ca78ba2173c653569787a25772213c427112a1a34192569583564ac47bb56938d0a0c7ab48c23f04b2485a174c69f05d15a3e30a81e702260b42b46c05506495a2e6b485871ad55a266c985871b355a1e1e983d525d137162ea85d10b9e37129bdc7ab109d3b16443966691f317ec47c405782a2037c02b8ec510123d32887d37b2d0e090412b910ead0f4dec88a823d223d4b7e17b839f05f24b7ab42cf65063d5a0e1e883c91ac55a061e69670837317f445581b8acff10ac00e8668a9670bdca5955bd8bfa56f40dc567d8f820c7a6e3c5d30baa17446e347ad8f5a4e6a63ec5d30ba232aa00cc019002e045262ccc5919320b5c63e4aed95da0b4c574567b8cd259e60178182acef07cc132567591b62d22b39c68b084d3d263458f489cd712947354db9875a0eac1d78db8a5ef4bdc0dd56718bfa56f40dd566f8662469aa68c82d05ea5342b36c5f90c3559ae0df813c9e9b014c02a8f4cacd34e8c14f829900a241d29b7c07700f24dbab33c61503d159962e99070acab141ca1584c50af50b46b2a82d0aca7174c2e88ebe9bd3256c30e42d198f6594c1688de89d0b0f341e48e84acc74a5cac74c578bfa0f0c2df4ad18482351a560cad11582563c57042d185a2315ab30c0d903cd597e275809eacbb1854b2dc4f303cd59660d880330b6204f2adfc5fd078656fab2bc95b0b49595660d82d7183d15662fc85589e8b00847a2565385a2319a80cc9e3252609dc1ed9018aa0b16c43c954158bb6505477b47a78f4e5412ac0c5eb2b0151063b69440862306440a283110bb5590e0cc96430391))) (q (ReplayFast.packedGroup 6 0x6d48e387e122ca1b4c4da812f0d0e1a0c33588010fe61ffc3fc923524025bac90e928723920c2c4a5c7a10c7e251a37ac7f90ffe1b4c34186870daa06d492986f511e622f493c91fb00920a3c0528125023e458c4a5917e8deb1fe43ff87f310021a0c343812f24a61bd48fc922d24ea223e02495468deb47ec24ac28f026106d634387ff0ff206d492987f90ffe06d48a387f90ffe20043698ebd036a48bc09786d50fe600f422a91fb24fa469c1938dc2836b04bc75e80a10daa1a1c34186d30cd620043f987f9036a125437a9151221a4494423c0490a320c2c9c695468deb1fe43f988010cd61b4c34386d501423af40978683036a44c424ac45908be47b492e922700760c2c10191a711de23d41938937137e1e7431f9247136a513c9088947237d06d60da914d08be49620dac1b508b2117c913924724ba47b44da803b237e469c1938331289e48420dac6ff0dfa44348a891310a3204c402492d6825f3af436a86870da6200435487ff0ff204bc0da96f51bde117c2288cb5221a1f8411b92892276020411741b58ff21ffc0da8e91025d06d609786870ff206d412491ec836b211c05081b50dfe1bf40978ebd0daa1a1c369866b10021fcc35487ff0ff2114424a87e122ca5b9cb7991db136a0d1426784cd1cca45648b991b300d2480c021833105721a7c20d92b904251256228866b238e4a6c4eb9270836b3af436a86870d06200435487f924b25bb42288073045e49b43f091c6825f211c75e868710021ffc3fc922f244e117c8928ebd0ff21ffc3f988010d0648bc343922708a20fec41380a10daa1b4c3358eb92456479491a923b099e26d48e3834503d6012437e86f50dfe20dc41a9177237613343f0915d0836018c0559237289e24ec447920f117e1254097812d057203fc44881b4908f3b0442384f91ae1399e914922308be446a102c049040939968f692050a3247ea423cebd014213e4343868310021fcc3ff87f911665604b2093a5108e179417182df1c9a399c7348e650b1a10349279225061647a2760c2e301413af636986830daa13e40508d6505b60b841718e011ce237aa75cceb3245d39d62c389789b87499c4da944f238a0cc490c40a18daa1b3c68586cf09f2370c6b783671abe1fcc40094a50141370e05087f90ffe200436986cf0d0e1b5427c922f244e370c73a8eb91d82572c9034eb9a44e10347618ebc9b871fe43f988010d0e1ffc36986cf09f248bc75c8dc31d923ace866923a9ceb02843f98801064a1fe436986cf0d0e1b543ff922f1b86342c6c885891b321f8488c8e75009a481c9134dc38ffe1a1c05095cb0fe6200419281550ff21a0c36986cf0daa2124891922f0d52489c1d78325027e481c6e18eb32a424acc9bb4eb3a3ba3acc3f08ecea40f114422f922b27b644928eed1dd1b4e1f6c6af51dd8a92193c42894a50fdd02863678d4d0da61b3c0508d7a9bd317ec6f4958281431b3c27c8d6f240e1fe43f9880106d248ec3fc87ff10021a0c36986cf0d0e1b549038369245e489c91a91e508a2117c8ee81f9245644940508345053e39da94dc68723f647b4b72845f238e4432903c6d50d9e342a761d22f0b1a138c76140a1a24a4794915830f00ea467c02684e701414776252912524560d148ae51238d9e369288cd70108be513c8ee8239240d39d688c85192245317e90a84512421178e88c8451223513e636787f90fe620043418c5f09f2178a680c5fd0c3a4ce450a45e3a53621242f182df1a49178e4248da489f3317c36786d310021ffc3fc84f90bc6144c73a81dd2dd23402748c24923f539d63fc87ff0fe6200436986870daa317c2f180a51bde5bd428c9151240a093c91d45e3ade213e462f86870d061b3c36988010fe61ffc3fc96fd0bc6364494d88491d225c0c0ee8e749d235bfc2f48e90ae07150c09f97032e095bd6b7a9130ae0b174c30e898111b64ddc0eb8cd4ae0717f40e88cf08bc737bc2f18d90ae03117c22c9223049e479a65accb5221a08dc8924cb5a51244c462384512275178e2a1813f0f8a178c6bd8d990b1632d40ed81d519aa33c42f083bb0346236494989e31dee357c3ed8a151b4d178e283853d0bc617a427f56fd89f21b5434386cf0da620043f987ff0ff25bf46c88543009a028c011804d03ae5bec0ac56ff8b8216cc29e56ebadd64a1ab7ec6d50da60292b7dd6b307ed5bde6c38d2301823352b74cd911b3e16346bd44f98ff220043418c5f09f25ba2b79c049046e5bdc91088f70a3238e64a1841a89f31fe43ff88012de61fcc36986830d0e13e471c56f7840a08dc1859220adcf5b9490a82372455542e2fd88ce89f31bfcb7b950b09f23464690858b0b1a347cb738d1cadf317a429e56f78dfe4a6c60e49d78092146418589d6adeb47b41279226ade71a0c40087f92de21bfc37e929b1a35275e4eb841aade3317c34188010ff25ba2b76d235240208dc90e56e9a46a0924900529f988e38f63f0944e9c73317c40087ff0ff234026f7d22f23f6093c8a34d01a3f609249174c5f8daa1a1c34186cf10021fcc3fc96e92de2138c3fc87ff0fe6200436986cf0d061a1c36a96e92de20fa43358e391c7a5bbc37f8c5f1a020fa4b7786ff18be4a6c6f74df3872a0fda6f7cdeb1bde162c2f4929f1be1317e6f98c5f2a17037414f4e3d8942494c93e96f324a6) (q (ReplayFast.packedGroup 6 0x99207ccdcb1ce622f447f40c9824206fc07c4089a69e503a002c06d0a9e0c5419888fd120222ec469892112da05bc0b8836d0b1e00140078e730192175462b400ba51608cc227826109f202240058055288e10ac0fe8513094208b401d954711e623dc45e88b5163200ec8b0828d2bf108b6185867d21ea4534100828d008223cc47a91a7134a22f44df83271ce61e8487c864509061c1c3b2914e80171254178800b21fa43d401f818d234e23d41169486801700ec005954685e3451c93391a500c20af2116c3bf11ea26fc46688ef0cfa081c3e2800b1e4e3cac87e90f507da147421c828d0f42003c09582f10c8a440c1a193a912320a844488898801723dc45a88f5119a39148d1843900160af2044d27d22a21164938405b889e02843f986a90ffe1b84044801f002e007402d80550b7208b411787df0ef61dd413f95410de23b1499a45b98ff200e4044805b009e200422782b101421aa437084f3183513e688691fb08b247d2158d289048608dc886405b80b6113c158449586120c2c8d54485a4e24854b3791c28563028435486e109e6029202dc0a10d52113c37087750ef61d8401c87ff0ff211ac02d408981421aa422786e10ef60284354844f0dc21fe43ff82b101121dd401c84850ec2016e27c8573099e141494f89b500b6125422f803d243236dc8e24495a4b2496c90886e3092915ce923845f24cd14168bf845f22f513e605086a90dc21dd43b080390ff244ec8a6914f136a133c371910321f2018c24a929f222d1256157823d0d3e083ca3094de890b113c370846b09ca10aa235c46b228e1154929446b88a2116489842b1889e54da0d7d6e523f504be8099011058647d2044c44f011103f62f489af27ca16e42e185090f1a55041cd839506aa21943f74089814210ac35484e50dc100e605088010fe61aa43ff87f9245e416482b812f0112113c01c86e1035e10ac2359125058648ac62d82b10eea13ec91a920f246e540c7fc807122ee03f48dd446b8d52113c370905908b248acaae87750582457491b920f006e14120d7d23b00aa467c19291e5061e13cc61040398112113c09788010fe61fe491d87ff245e028411981af00aa013c8cf91e5224a063422c88f7245622d44da8039237506be119844f20b206bc89284592456557426789b5058245748bb91bb241e00dc02d86c2835f08cc82b90590586098491591e5241e01b43528c5b251648d48ae820111de24dc6e593f122ee135491b4089825e20043f987f92476415c82c87ff01420224892804f189e12141619447245606bc8dd807108d608cc13091e5241e19f404f8495026613e48ae950711de24dc9ad940f068a0c9c2a4928289f3416482b82c32456045c9f19176892b17a491d919f135e4f940c6850b031223bc1938937281d11ae038848528cd06be3fc880120b204bc82b8089224a0b0c91580a10ffe48bc3f9923b090a313c02786a9035e1b8427d80a4835f153c119826123ca483c33e86a5068a25244a8930f120a541c6e5915d2a4a45da044c7f9100206bc8dd805d092a457401b80890ffe1fe4400922f035e46ec235922b0a9e0174a2b4495a51604ba235c7f9100204bc3f981af237611ac24a954b09420174050955d08ce133c8ae923522ee00dc0558089115e22ec14880c6892b48ec02a8325233e47941878d42835f04bc40087f9035e48ac23589b4835f018409788010fe61fe491d91e50cfa00ec683928b22b904be3fc8801244e1ffc91787f3247606bc8928c95128a22dc01e812f0116483c044806100ba48ac8dd89b50dbe4c02045c05f047e022a1a2c6a5271d06be09788010fe61fe491d92270cf60284354848b035e1b843bd8775246a48dc24a915d024a0d1224ac4a50086269c4c4434580960d147fc922b22ee509c4d98c6e835f04bc3fc87f310021ffc9178eb3244e08cc36d91e51bda0a0c147828d246a457425e81250e563144076412f90021fcc3fc923b244e19ec3ff922f1d66415c82c80a10d52113c22f8451224a48ac26789b5238e45dc8dd84cd0fc215b42b98063098a48dc2e5812f046609848f2920f00924fc447e92e3261e106ca838131031a12848ae8283233e04940d780ec825f133491b84cf22ee0abc370834522ca13cc3bd84e522ba0b2491a84a518fd028609786870d0620043f987f909f2247c98780a1246a480492c888f250d02863fc87f3100219ac341868701423af409786f509f2247c9878cb5092a370c8f64cb5996a5b946e18451009248acaa392709b87489c92e830b13af0a3c0ff44f98dea3af434386830ff213e44eb8cb5a4b2114493649d789f21bd40da812f1d7a028436a86870cd620043f986a90ff25b944eb8451009248ac9389547108e146447b86fd1c71275e923922724ba0c2c14781ff11de24dc1b7836b05b60c9c6a39165242113e60da812f01421b5434386d310021fcc35487f9238e1f848b28cb509f2270444f89d6996b26d4913925d23da46fc6e1921089f304bc05087f909f223bc4ebc9d7092b125426687652405275e09780a10d0e1a0c40087f30ff24804b7782e1026113e649b89d70d521b540da91c70fc24594369812f014213e440087f91969370e198830b06d532d64da87651b8632d426691ca9b87133490f4cb580d232d419884cd246d32d670d82db0415275e49b86a90daa) (ReplayFast.packedGroup 6 0x1e647074891a08a1f1421885bd07320e7c2e18fd70b060d642ab83351c3d223e415882d07ea18cc44648478ed216023efcbbf17c61bf45f34243848650723cfc2ad1c0113e627c8f0908a63c123c6c5bd26191c1e37187630e0d1e0e78e8efd07460e641638241055a37f23b9d30511851416417882d0d6614122b6c05d0ad91cf626690dc8deb35f46ba87051a311b0e418882f080a5a3a322c82f105a1ad41a987ee8c7b1334839463589aa42f22e2c815214516e6418882f080a561a2c7c40526c115ce4cf941c8adb11849f445058ace1fba27cc45b08c2417a269c66d0ec61af2265d0a308b63c42262d08108aa3cb225dc33306763f2225ac4b51e22421422a9064896b12d4782845920bd12d6228845f1e11125682084572079121626690aa8907120c229845720c9120e842845d20bd11f662d90ce88d70b9c485890f126e26646a386bd0cde40b221cc5d32dc110de08e89d088571a5c34c901c8837316c84643ed98b641ca1b7cc5b214d0db68108c811ef10d36844906b08aa3c521a1c88706fe53b2197c6fd0b010ca61948cb90e0a32a2194c7010dfe32aa18ac67108a64f02178c6a70d6209a2167c5190cf61e82161c6990d810af635387730dc108c66388c6105ba327a105c39b069907f64c884ad2a4106de39b88c6835f0ee437f8580832b17f42e985be82df17f42c0412f8bca562a07ec931126a03e646d929712b6032e95592a081130f64ab5405b892e4c6201bc4891dc1002e147824b1c81001611b81b6800700e43f987ff0ff2113c02d82330db60014001800b04c24844910921923b619ec28c8c5f0092551c8e388f511ee15244b689430b1e106c30a84a1025213fa005c7f90ffe0014005800f88d615cc89d400b80b62004b3b87f90fe600e422786db000a000c3ff846b001608cc05086a9080a133c265800f228e445c79691511e52311c040910d0a3213142a487d30fc215b49d58049108e551c33485cb207609fc41988f509761cac4b682970b1e185409384fe801f00f422f850524fa460445791fb261e551a005c23324ba44c492384cf23da45ec01d918111e2551a001c7f90ffe1fcc400803900b60014007800b0466113c044917b00ca0aac01b846b2262491c4da91bf066236dc1058003289900de92e91ed061608cc01b80cb248e26d48df84cd26a21a7c92d40cb8d4a4d4411691be81134974119844f099e491c23581af061600dc1168089066246fa01bd25d009a150c19293a12341002e3fc87ff0fe600e402d86db000a003c119844f0d52117c228800b136a427c89d909b24e219ec28c81af00920c2caa388ef11ea23dc49b89ab137e250c3d0841b0c8a18fc3c184a11b9645f408f84ff09aa134c264926f055a1cf41068851064e1fbc2b8862b0b95002e00587f90ffe1fcc01c805b000a003c228845f040e49c48e69151099e0cc48e380372309002e3fc87ff0fe600e402d8005001e11441198519019606bc8e1830b0015032e3fc87ff0fe600e402d8005001e146433d845f0466032c024830b2a8e002c47788f5126e26fc26787a122da18fc6e540cb8ff200e410391b3221a0cc426791c722e600de26687e105560b24695400f889e494c93e823323f60124aa388ef126e003c4da92670d4a01b46e593f10195003eb3791c480170cc41b5891d001624dc31e400b923e24744de893712950016201844f01421aa43fc928b000a133c007800b073220bc1d188311f1a1334334967f21ca07cc25b829d202640d416790d905260ae4588400b801e0014267844f136a4a2c01c88010fe61ffc3fc800b1fc63e2c07c82c1206600dc7948075018500de01b8db681f342c487485b70b8a5a3402a8fbb0a8210da005c44f000a016c40082c30016500407c400b8582002a07cc0050586003c22784cb099e26d4201805b0072028440087f30d521ffc3fc8017003a5a3402a84cd089a1f4c3f0856d098a172c23e9335253217b42f580f9222e488490c91b922ea466c8ed805d061a04ac0f58a5b253903e635493ab04625264b6781e2801f0014267844f136a4a2c3f987f91ebe45a47ae915722a60b0c03190f5001e456c160915900aa0af48aa400fa5161fe401c844f000a26d48ab8f5d0fe645a47af805b0466081c198800b006a469c8ac400b899626d405088010fe61aa43ff87f9288e10ac0fe84b5095e14b49f29327004a133407e4005a516016c119844f007202843f987ff0ff2002c0b7804f18b600148b4916122b2459c8ad830b0cfa0a3c0ff88ef126e0c541169156800b0284227816f009e313c2508c5b00b61fe43ff87f30072002c119800523b64874020828d040223cc45e8e73032a45d2002c0a1089e05bc02794470a26313c2508c5b00b608cc01c87ff0ff2003c020812f23f648041488005045a46ca007c0a1089e05bc02794470a26313c2508c5b00b61fe43ff87f30072002c11980f9001e49f493892870526001411691cc801f144c185954711ea24844df88cd11e622f44778937001e1214116c0712a55003e036800e81f3113c0278c4f0942316c02d82330ff204bc90086a5052203e48b9819580de517a065d17f09aa49ea007c00f041e18d4063c63f0f41003e1b5832f06520a8c3cf836f104e0ebc16980c70196065400785e111ae052446c81a282df1fe43ff87f3014200e402d800b1002)))) (q (q (ReplayFast.packedGroup 6 0x1f241998beb222651bc97f41a787f2103c22786510cb2100c20296a7227a1b840048e390c4a069c21e800f0ff221a48a287c917d5069e32f86510e4a44fc3ef865f0ca21c9489f91430cb2198c20184090a8614f409f85cd0bda10cc5fe8bcb18162adc2fc84a5106e069a219c409080614f42f685cd0a8604fc89f843317a2300c55c8701094a17e459d88ad16ee0ecc0d34433a27e1bf42d48ab087f3103c32f865107f22e1c5c88db7087a2e0c3928b930dfa44fa1fcc403080a5a9c89e80030ca219642278403080a5a9c89e86e106f644742078e39228619ec0049133086645143c283f910a21f344e289bd0f420c2c88343f98ca219642278403080a5a9c89e86e106f620748998009228a15548a18785081e38e433d843318fe189425a851f1b6e27bc5f18bdf17d60fe45f3888d0ba60f4c30b897f1302278c94b90c9134e2d4c59682152c1e09dc5a643f987f2101c20488330bde1e6c2e589bb09a2263439991408a3f10143288659089e100cb53913d0dc2103c31284ff06f6207432f8659080a100c20485150ebe147c5f1853d02424c7228fc6590cbe1d7c8a086510eca44fc392887f087a2e7416d8b52887b100c204963e881f113c328865908061014b53913d0dc2002471c8625081a10f420784ff17922f2c5eb85f900064d148a2897f0f92278c5c190c916a214560829648881f100c202800f087a450c71c852121f6147c28a840f0a26113c328865908061014b53913d0dc208cc33d8009226610cc7858f0f0c4a197c1fc88130ff2109c8a287850aaa24249a2897f0b5a27c4180910703d6551c37288ef120e26343af86e722811b9632883f903d6551c47788f5131a26fc37386e50f3a450489f8833259127c6018801f02bd24268a28031003e301c3e48b8d294a057a21ece39081a18947398e392286148420686510cb2113c20184052d4e44f4370800918fe12d432f85f9001e4d144348981252e10f45e5872517a21e644d38b67115a2ca221ed0fb0a2600c400f860f256217c40ad40099c72100c20284b51d7a31fc8a18e691d822f6c2068bc30012183c95885ef0be22fdc2d48ab4801338e428a840d0c4a2fbc2e78bf313e2100c20296a7227a19ec8998f0b1e1e0fe45fd85fb00064d148a2897f130a1a843c285ad114a002437386e50ed50026a0f864912922424004843c9d833af420184052d4e44f420284090c123b02734c6511d7a100c20296a7227a197c2048db70a7a16bc2f58725227e3b047344ebd9c72189432f8651080a100c20484511d7a16246db853d0bd61c9473491369d7b101471c845108ba44d489c840308123af429e85af1d83000c2bc4ebd9c723ae628c8a808b135a7c5f7858917bd38e62019129080a449c22b912b1c723ace402800e9d23101420495089c73100c89486251c7216345464e6997862fcc37e8bf69c732a0471c844f0ca2100c312865f2db236dc39284ff225a049c878829f0522293a71cca6d152a100c2279129080a449c22b912b001e18940018805225e15346f7858d0d420b6c71c8db7150138e627f8121024e43dc87880670156528a6f7c405081254245f74ded8c1e38e2312c403080a12d46f68def08a2116478186249ccb449c720c45d226937be2018405096a37bc78386249bdf100c20284b52ac218926f6c403080a12d43128c7f880a100cab08f0c8cf317f41e492f68c571b8c7d745a99bda16a43178679080a18ac31286331cd2114484d462b8cf210143198e6508a2427a312c407081218ac31285ca98bf161430d45a98b522a322f1d2c31691109e20284030bc6109c88e8811223d16a62d489f69667009c00f809e8b5313cc2d484f30252049c5998c7f150217a47208c5f0b0a370e4c085a498ff37b42f088330cbe19443928c7f130237bc53d4c7f880a169430e845f08a217dc8799137094a370a5a3c1ef03e22262599cb47166627dc27985a9952a139c2d48a7a96672d1c32f86590ca2198c512812709ce2ccc2798bfc978b17844968c6c9667007c018802d004e2f14419865f0cb2194433184030ec21bf4392915f053e03045994b479bda103463f8b4713021694739ca2509ce2f22734c6332161399631990b49c83100c20492ef18de36da71cc4050812518a70dc4e114e537be46d92970f1212946364ded94e613b44fb4ad5880a102456a946315cd370e20284090b4a18742c285f90bf62f0ca318bd69b6f17a4a7e45a9877617841978eef0dfa16a449648bf917e03fa33cc6330c5619e265ac3c507dd32ae7778a7a99532a1c2c38a8098ff236c94b93770a424a82637c795027e3f0a630c82d0c0e4ac262fc4030812236c94b9377254204fc3ca8544989f02dc3684b478a32146c7e14679880641f484086252561002e33c800a8ddb1ba437682ca9633192c32a872895f306a4a1280ed00520a0c0ad85131bd9083619982ad041927460399464936759dc57c49af9e920b940d849a787721bfc2e9883e834f4b6c0d34999896e1a243be88430e4a1cac3768b4693131ba4ae987249297012420c48838bca220a4a2c28f04924d6248ec6b312f924663ee8578921f51f47e4490b87764ad463640c5a11a153406248ffa12243842a690aa882f0ab420b48f1a6c64b2c9a9477387460e643b9489b8a9a4b4c44d48bd8482095c80b48bba5ba1862457ce331c56) (q (ReplayFast.packedGroup 6 0xd8c1d492951ded32a6203840301b617c426186f30b0131fe27685a2980f0024539c4ed14e523a647488b1105a301c4348a9514da290454d85fd075e16a4307832f1472198c53d4c07a5d623a44588a9514da0b6c52b48e993ee290430780890f8a21d4a8a83d9059a2a1c5328ef702d623a4451855d15025b6454d85a903ae28e2601c1971f6d2ff62e68317032e4ac2507c3ad075e0ea44fc8a2f287a283a5fdc8691fe92dde55c85db16ed2fde2fc832e95532aa42d48b5e956717542e78ab2916321c430788b097e725544c248b1ab4e10140138407005a22c2256c4ad07dd2f7eb3a898091631d2c26f84f3116204525b3c19917bd2c6e1f282cc95572d9c58d8b4915552f264bf8a17a5263bda500c5d30ba22f423efc0091792285a331c1970be24ac218bc5d50ba22ac2057c547015e1afc52b8a9505aa293a057c5472b6a075c2f981971056197c32880310cc61ca43ef81b1015e0c5caf082ff074e0fc45fb8bf314012fde013865925fe007ca1193f497e7283416c8a2a862f065c5c883f1062d2e4680683f68fbf151cada865f0ca21ca462881a92b6e00c400f815f06361f7a2a3c88118a256d42f981d7172206c432c802717e653b41fb83d317f62ff45fb85470dba4fd25fec88118a2075c2f98b91036200c400f853717de057a5fdc031003e285c004853720d2057a5f9c88117e631425fbc77b2c052fce407800909d629ca5f7c7b310fe31425f3c0d925752f7e41693c897b71c6468247178e2e34125e5c71910912f2636c9602978720b4a064ba38306160a5cec88129012e4e2f880db03612e4600f802d2db6220407587192b692e362f9812703612e1e1b894e6970717bc9ce4b7385ea0f7c9514b6d8bd615125abc40708061c8c06e92d496a7100c20485eb0a7d2d3641581970be64ac259ad2b3034506ae0d591a8965b0bd41b88b2987a60d5257fc38106492ad61e7955093e327c4958884b032e2ab651c8a258b522a6a4f8c9f1080642041cf8031003e2ad42898521144a3ef40af831f2026101484f8403210219640138375102e0e04863822f155a390a56ac3c511f12ad64f88ab50b4229cc202909f0806009c00f952b09892ad6809839f0cb2009c5128b6d063e0dd440b8381218e2bfc1178aad847640d2512d0130062007c180830f02be3ef24f8c4032102102429e8eb9216927be203840921d243ac2e549c393024a5c65249bb9952186a4c6c5f70bf617f42fc8ad492130dfc1fb49078b522af23efcdf3052d1f2e5eb958f167d1e8627486e48f37400c85c90cb1c223d4a373c12701851b960048a728cf72ee42d48aac8c4b18945e587051671189637e86ff165116261268235242d15562c58a868a3f27e42d48a2e834f0f549b54009801204a400f844f004e027c004c44f0cb21944202840300120fe40d3851f0dc1069e201840500120fe428f81a6881f595c4ef41a7834e100c202800907f21b9c2aa88050ff2189443482331bda1624201840f0a860c945408a5d15362a1c2ec8ca50bf22282207c40f10a219ec2c480090062009c2018f830dca1154928924f23d21a843c2803b2a8e23bc4e187cb0f9a155c193818923791b962078589080a100c00495610062009c93294d103121b9419a8a648c4b100c202800907f215543fc88050dce19ec11985890c4a1e8401e845524ca498c3c2879b23dd103e018801f0806102420747a1880616243d091e8881f103c0af47a18b12100c202800907f21fe49288805249e1e1433d862500761e6eaa3830b0f3623d44198921292a22323cdc03b2a8e19f418588f5137e1e72372c5890012101420191c108aa46f20d3c403080a00241fc81a70dca19ee2c48009080a100c91484552449069e2c48009034e1154201867b24a2198c31286510cb2197c5fe85550f362e8c6f782e105b6289459a8b570a2a55fc5c687c9180d1e6e20192510cc6194432c865f17fa21fc43a8c070f3649343b287371d22492c5ab8bef0e4e1f24b078b8c8f37301c32f86590ebe3a4426a8bef2c921f245c6467b8012100c202800307f1069e201840500120fe40018403080a00241fc8589034e3acc93141a7880a16249328403247a0d8433186250ca2196432f8bfd0f2a20740d3887f08662e8c5ef840d17924adc1708b34834f1e5433186510cb2197c5fe84051806069c6db8bdf0f322dcc33d8727166a1bfc930467b86c219642028027063e241c17a92ff171a0ccc90941a78cbe19442028725034e49822c4c403080a00241fc8625089e197c32c865108b2117c33d86e10dce399c0078003100a4914921879b1d2216242198db70e4a069c920479b8f0a08cc22f8459080a100c2c691e7007619f4aa3830b21051b9e201840500120fe4372c813001d19ee201840500120fe428fc77f001d0fe6924845908c6117c91f4009801215543bf851f07f115562018405001d147e20284031cca12962288457225510ce3d8843c884f0484164440f8a7a17b40ac43f9880a100cb524009880a100c00483f92d4e3acc89e43f9880a100c0048e3908a211747599134834f197c32c86510cc62ff45e486fd1805002671c86250cbe196432884050cc600242a481a708a2162c2c48bfd1b6e10f45e4872518061bf489b41a780121964202802708065a9c89e840f07f20c9c0d38db7001e000c4098427228a) (ReplayFast.packedGroup 6 0x96c128910c95fb474c124824d046a4822575caeb160e37440d78b0a957b31a45154a0796422ec4ac78bb888ff11fc2d249ef8ba65a5a3cdca0716be28ba338ca0714560b5450640c5957a2f5c5a48b3e806f16f40d58405080e137c415882d16a619c401b8009151a0314023c4e116422ee40238bba818b20ac338865f0ca21c9c0628037001206ac5bb86250f3519c627584e5006e00244158bb916422db4062865f0ca21cb45bb8bb10e0a2df2219ca1d145e1c1450344099ff63fcc28c900a818b20ac32f86510ce21c9c21980370b7a0e7c202840913de204c40287f90dbe0c7c2bc84e10c4a400c85380c5160127be2de83990b6a27bc40683f68ce313ac219c037001220ac4168b2117722eec219877f0ef6404c315c28f21b110ce5a98a8d008f17ec0d78bb6806f16f42da80371022202c4f7403795fa20ac32f8651006e1394393403795fa12845b685b5080a101c20184c302362ccc21984a10356100c01b90731fe641ac3b1828f167213d4590403783561014023803721223fdc3b186930ce1011e33b90bd1ffe1d946da828f0c5500de01386970cee1da433880472a6a08cc12c80371df1011e01e80471df2587c7ca4b3383561014201908d2196400c83790b90ece093434e80490cfe114ca9a4afd96da2dc432f882b0ca21cb45bb8b9717322e8c5d38afd09122cca57ec82b265a09bc57e4ba796e206ac32f882b0ca21cb45cc83f50f012e8e41584050806047c27e834d17622c843828bb897330e643bf881707ed2e5e5be877f21b12df6201906f080a42340d590b908a61e6a5bbc01f005a046c0754b718cbe20ac328872d080a100c312908d200641bc86c8811102a201c85c9049219e0c2c9844b6d8b7a06ac7bf4b5f8ba60ee44f8c8a1107d27be4f889ee96a718bc3d04317849608d4126911483570c5c54684ef03552bf657e8b0b0e0a2baa598c10112712c065808b7103f22cc259dc38327cd2b2e2f987b11443057c0d84317835622c418b84f314651f2e5eb87cb167e30545a495b515790c5e3988a2103561ddc3b88317118e0f3c3a78a56862f2804ada831690a717ec4294ac98e625aaa532c3cb118d288627281aa8cf744c433d913a8ce319c4024824d2a6926ee079936c91d35934acc47bf8202510a373c119018519ee22991488ccf2f7c30b46258c4a302c59d870117a10e1e2fe8618835706ac317878f070d14ae43786be89ab5b640f144d187a255420d0c13f016e06821c3c38713ed10ce2278b33069b13e41a643878cbe196426a84d10ebe06ac39884e709da13c454685850cbe194401386e7024e0e1c1ea81d10b4a10cc39292bb14c910ce2028031004e102441592b10bd6168c43f95e307ee200c5d14387951a0e1c5fe882b14010e1e1c38c11175e0b8459f827705c20a5c59f43878b0a2a342d2897f080a101c20184090bf6231c1e595bb070e0f145648ba717322df419789391756168c3d8882b0a562db20d5c73100121e8454681ab086623a433384ed09ce2eec5cb83172d55199e3d081e8887b0edc14881a4886710cc0048e1a886706ac3d08a8d00121cc418b866711d219ec4dd84330c3a25fc4c089e311b610f40d1813f16a62ecc2768a20887b0e1c1d9885916f62fac3df843c88671e8454685fb08662faa510c1a3027e2d4c51049bb8b522ee42768a2e8cf7196432f88e90ebe0f540d587a1151a0c5c3988ab715622af42fd88c70cf60e1caf4832f15962ae2333c7a1151a03c40d587a1151a0c5c39889bb0cce19ec2768a32937726ec32c865f0ebe0f540d587312bd22a8c565c3d50f422a3418b8031004e17ec30e897f13c6214c3e28e912bc606224ddc6590cbe1d7c1ea84d10a2606ac3d08a8d062e1cc43288031004e007c39285f5120e17ec30e897f1302278c46d929710a61f14748867b033257a4958934b03120e7c5078379063a2ddc6528aaa8cf71e8454683170cce13b433d4907920e30520d5c7a1151a002439888e909a22d344dd8a01035607345209669154506ae0cb88e909a22b2c95885ed0f422a345a687310012197c4dd8a010ca21c94201888d16be29b41d78bbf0c4a49e40d592590a362fac2fd8580977f1e8454688e909a22d34004865f0cb21d7c4dd819715964ac40d686510e4a4aea5b3cbe30dfa2efa565c7a1151a23a42688b4d0e62002432f89bb1402194439283a31596223486c8b5f053218925afcbab2d563052565ca01039a283c532861d150f17ec2fe8ae694cb25fc4c089e3252e2b04acc87cb1829283e1d1829893772d342708663176e2ee45dd83a30bf606bcb178b2091d31e843c7c0f1151919ee18b88c707a227f2333c7a1151a00245dd9669159517362f694fc81e300c401388e90c260f94078887526821e3caf440f194da341453288e916ce1734309882d0c2a283c004867b01e2199c33185ed1376260494b8a9b075e32aa4ddc9bb0bf22a1a333c61511d2283c004867b03d103c6333886901e207a233dc031004e072c27681030cf6121c434878e941f23a46db81cb11d229942c285a513024a5c6db882d0c26198c5a68a0e96a32d4437e8b5e941f28745178a0f1ddd36de47483e50c2618540188027155a21a43c781c9024207a2682c8e907ca0b344348aad116223a46f6859d0c2a20b43098663039613fa532c8b1152929765328a5d150e))) (q (ReplayFast.packedGroup 6 0x20bc31c86b30ca2000c0508b7f0cd1194610390b5202641641248831218e099c411824515ee25f484046399fce081c85a901320b209242de85c321de15f42a892ad04ce5402106c20720b20e641cf820d11fa240498789270ca226d487783570d460ccc4108009202620c441792ad0d5615243e786390f0a47fc8758f5f0d0a19a40918a108ca3416485a820d1206253c47e930f2026092484f93910c53404c22b8451218e42049458c5b1ebe080486c44dd9bfa3a1c0019110886f1abc417882d0fde152421d84570006431a106d0130492083484f86a5281e351c6e58327054210dc7c6420da02609244da90ef0d4608346e590e509ba3e32311c399073e1f141ab8e1c8bef08cc809824b046a3cb44e890348b9b420486c90130746171c2da8f5f053a130c1498e6a8b2b141c2ca853c8b5309dc1ed83a7011e1bcc14c452b80120f6c13b82f525523f3c0ce938929f600cc9b795628a3f1114a47447b849a0a3423d44078d5206d437040cd819a0562202c2dd05c639da201d68b1ad906ae1e1967082df0d84b1b40f18ece1192062c2f311ad02be17a901e813b25944ae4009801227da023d4c5130100b608083e125e1007e2ab90ee8013301c0238a41008e007c5a981e3032e00242f68bc3151a00b45a686090b0a13cc2d2897f013a2a8c4f184e70cbe19449a18729024e3ccc2fb8a9514ba31a480c8a56805b011c004801f0c2a00b40f1882d0c1e300a023c611015d00b60168585180d00b600f84e7140229b4279802d152a2a8c0238a9a805b13cc5438615003e078c570802d15b5002627981ab001203143d086310c52188c630839710c903163c7800996a60022018c3e125090026018801f0012078c5a6860918fe301a004ca73089e00242d1860d015f06ac20284070206137a018c031013b007c53640318062072c5564031951a007c0f180311529011e1e183af2aa21d940b74031950e2a6c016c3af065e32a453d4027875a32d200fc04716a62a34078802d150e18744bf89e3004e007c01881ab013a2b9c63493eb158502760238b53151a03c40168a870c3a25fc4f18027013a295c6348aa2813b011c5a98a8d005a00c44918aa2808f007c0188b53151a174c2ea85d103ae2ac45ab8ab8805b00b4023886f1559011e0d59592805b075c00f4027813a2a5200fc1ab003e009c519802d039a147a013cb53151a009c50e85d1003e02745158031035617ec30e897f13c631a486f8a0c805b184c01b4027803e07344fc81990b5228bc41585ef2769007e4fe809d145600c45a98a8d003e00b4b6a89f90b5228bc2958a3307a2009a016c01f13fa0274515803116a62a342038403032e17c40728bc3098628cc39183d1145e174c013c923036e283200fc04713fa00c4013801f005a03a405792cf022902be5a98a8d143a174404e8a2b006206ac2028407274e137c506860f079a06dc519404796a62a3404e8047150e03140578a0109fe18744bf898113c64a5c51785cd0cc61b9441c8795018a02bc04e837f0cbe1944392885d00611b965a98a8d013a03c40238a87140218744bf89e30dca2af439645cd876a329441f883d16ce1e542d085cc8cc702745a98a8d0cc62dd2062c09d0062197c3288277018a21fc392829881e32d4c54680f1154600c43e581cd0fbe22c435f80c50f3522c601881cd0fbe06ac43f90df0f351f7e04e8031156e16a4605887f0d7d1f2e5a98a8d0bf6027401881ab152a29ec5a5897f13c631a486f8a568f372d4c54696bf120e189455440af90fe02ba396cb5116b51b966088bd70dfa3052219c3d3086519c61b893248cc72d045bd86598bf631a2312c3cf036d15561ea92c48a8f036414b409d89e6009c32c88872bc2031497f801f013a0e0c36d965f04d902760138659110e578406292ff003e02742a396c50062221c2a383f7072a1dec14c4547804e007c04e8659110e578406292ff148e1f7c40b8317a1160c5c12c91fc818b00c4af081ab0cb20f5413b95c1093500c601889f6806f21bc9a0403189e600c401b96d9144900c60188a38806f00dc023cb530f1d00de27381d116a62a340188ab3006e236c4c08046806f197c328872916a62a3401880c50bf628e401b8aab149e21fc459443386e254fa01bc5db150100c601885f30a8e197c32880370e525b7a01bc031169a2d4c21984e10c12168c3724031806200dc4ef895b16a62a3421996a1039a011e30e85a50b0a2632018c4e5006100de32f86510e5a00c44438b53151a22c421996a1039a2b042fe861d1302236c3e58a8d2d4217f430e897f080a101c27585552b7500c65a98a8d086600dc07880310cc62a3427080470c12168c004403183ae19c45a981d709fe113c00f802d01d60734312865f0ca21c9c32c84050062009c201879b07ea0e0c1bc916724b202741178183008648048a690ff0cfe341a3cdc1d7039a0f541fb8b53151a03c431284ff0cbe1944393879b15d61b7c5808489131a293a3cdc027003e08cc04e879b23c20954885479b8492092c8904555951a5a842fb86090c3a168c4c08009252e281a219c1d716425b640cb80370bda4ac45a98b0b16a62a3450085f70c3a260494b84eb0c12281c2aa84330f352c86b6c84e5032e00dc2f692b116a62c2e54685f7149d2c1e1c1958c949f293c54a81af15352c061fa826e84b7) (q (ReplayFast.packedGroup 6 0x45a09ad0ef218e40d42c28fe70aa20cec9e58226811b161402e90ef202616f42e1808d218e19cc09a95ef132a24dc1228fe70afa4f746239034848b0174877808d218e404c33981352bde265449b8997261e045c796803b12ee090c81a81f30d861a2c3154243a02643bc86386732bde267445a85851c6e089e7de95531031045e03f80032026013ca4d9035013e320484b8f8d022e3d7a09ac05d21de023486386950b0a000c2de85c308c63cb403a84cd18b6133c22690e521b23e342be84d32936265481a893705720194107408d8012161402e8003106220bc2de85c30d0e14bc334844d0afa00bc046818306f6290a046ca430db60e0cb048a9114d20b6c529405d80060d8402e8039218d01a6537866880bb26d47f38003100642d4809805d1e5a50c481a823b0d3201a4046845d2102133462d84cf21ca43647c686e30ec60ae458a408d800601747969431206a404c11d80750ce60b0c4cb930f0fee43ac0c68fbd009a027c09190971ebd01760018803216a26d47f390130076118c129805d011a22d44ce86730d821a4c002c4cd21c9000e8099059000a3cb412782450006431c3398227045e427c28289b5216a3f9c231805d026a40d4137929e845f11b48094227a026000c86380051e5a08bc113846d213d08be00190ef1036431c82c9013000a3cb4127903504d6090c31188fd08c24c3c84093552aa63ef2113c003048a0014137944e8007089c001881d0012000c87780051e5a416411390b52026093c01d8831105e1a1411786690b721ab484f8637206908be00190ef000a3cb482c8227216a091480981f3206a0ccc4e98b7f0612117c7de95532101000e0049059202620c4417839f0d5202843f980030cd243ac18f830b16c9089e11387ff21dd089e0048245044e416480980051e5a093c01d8831073e170c40590eb2a8e23bc49b8243206a07cc35693d5045d09160028f2d06ba431c12281f3062a427c361901320b200ec1278327234e43ac346908108c21a2486c86b709023f9c02e800a890326d4b48882086bb09140f98315213e1b0c35b822720b2404c0028f2d049e00ec1cc839f0d0a1a1c87590812a8e23dc4a18c95216a4cacb488358862b002412281f3000a41648098831074620bc1cf8315218e1ab433486850d0e1a0cb4990eb098a436414c830b051e393a18ad013000a11b47964245864e416480980051e5a093c01d8399073e40d41ab8355136a0d72113d05920260014796824f00760e641cf8245064e0c54113903506aa01fc1aed09f281e23f4481930f116a551c72290eb216a1fcc1ae94f9218d089e122905920260014796824f007620c4417821b0102089c84f852f0902431c22d95e68903416480980051e5a093c1cf86850d0e5a4c87584c50616383a18ac399073e0d5c03e8358848b416480980051e5a093c418882f0b7a170c122808100fa427c7f3831521de160c19a85571c3e3ac410f84c508b614bc34390c6862b020484f8f2d202620c441786b50a5e06d423690c6848b002402c802520b220c42e383a50b7a16d481a831521de120484f807f0a0a4d847f390b50142208c3468331218e09148404481a06a416480980051e5a093c35284811206251c7f38077130e3e32240d0350d4a0c54877905920260014796824f007620bc41688b51c8a42d43fa90eb2a8e23bc49b8d47128e3f9c03b856b1f1a1fbc15c86af21c90c5682c9013000a3cb4127803b206a016499d893c800b416480983a30b7a0e641cf85c304920014037807300ea01c47c682c5206a427c7f3835505560cc426e90ef0b06155c7444005a02641641248399073e001418a853709021ffc4058357063e098467d4537a0260c2c40590ea89030c54002901320b209242da839f0b86202c875831f0a6e51942408fbd21021514a2a453780121ffc8778831073e170c13093d516c640d21aed01306161fd48754315a18e001429b835d213e1a5c18a90588a6f431c002901320b209241cc839f21de206c9b290810c5218e41ac85371c86427c35b96908a6f404c18083091f7a013429b93b28c734d94840901304920e8c417882b0ca23ef402685370c720c043e1815f0d1204cc86c82991fce0a3c19a8d148c73404c1d183990c711946809824907460e6418486399c86197c84f4629a1de404c82c824907320e7c81a826706ae0ccca328fbd063a0c247054315a02619cc1248629261e265c35e83150ed2420462d90d88c53404c84b93551ebe3ef40929450800b001481a8639104218a40f986510d8518e600290350c520e8c1cc863904c24c14a714639800a40d431c862903e642d441890c708ba420448e88228c7318a46238399074616f42e186390afa1f8432fd30525d118e60f986290d8619ac4da86390ca31a1440e4639a0b243bc8098249218e57bc4cb930f212e3d7c025822c8c5300240f990b520264164124839907ee20c41d1882f0b7a170c84f820d0c5218e42bc86b526020d4c334826110461a2434690c721b20a64840828f1c8639741b18e628c7342d484f820d0c52404c82c82490c8a43bc2a68e7b1c5918a684f90b50b7a170c6bc8fe6841b00240f98831105e115c22890c721021ab43438668800b42d48099059049208347f38639213e535400288fd261e18a231cc0091fce01a482c833107320e7c10383551062) (ReplayFast.packedGroup 6 0x20543be8f110532063422b8dea845f118c22d88152109089e12682591df1084612e9536841f01bca1d420d8ce619bc805420585861b0434a9030836b093411a9024831b3be41478f18811b06340469002831b0a3c1468f52826b0e8c14b8971141d045e3b4867700920a3caf2408d85223cda03bcefd1df23c7478c82ad0eca0a3c724406b80d201ac147805d0f3e40a2035c5c30b6a14f47f58409055a3a3a034c5c30b6a14f46f58e6d0812017611a824b1df9007e001877f111d0016803828f2195000e8098003000a427c02e90c700d217dc7de806b210219fc08b90b508a2375449d935b003e40d403b8344803f000c002909f00ba431c0348117216a17dc7de901300d6420433f84511baa24ec9ad81351e5a146c2e185b50a7e4ccc04694311fce007c763413586c2508401c90ee822f017408b90c680d701748638003102e0024002909f00ba431c034823300061a1c40090ef0d4217dc7de9013106220bc2de85c3216a15e42a6813500d62ed44a6866911a61ab481a823900da3cb402793e11fce0cec9e94135a16a01a4002909f2026083411a903480d301748638005213e000c2de85c300d2200440b80770af242d409a845908a23cb48408263009e4f8209acfe721de0e641cf8459041a3cb481a835f04c60cec70f406980ba431c002909f000601a403bc801102e43bc2a690b480d301748638005213e000c034807721ca1a740358951120a0234a949034811b16f42e193330117160c401857a80d70d1421d903500d64ccc7f34077801201a402e90c7000a427c0019013106220bc2de882b0b861a9c03b8afb1c66203433490eb0cd61a1c84082471f7a022c4a48345206a4ccc4e881b50b05022e02492e3261e252c3cc820280ef1a9c418882d04be40d4352806d068a2544482820f05421dd43af406980ba431c002909f0006404c716825f04c640d479683450076254445b808a80bb001484f90130ce601a485a845700ee43bc2a6805d086901de001901300ee08ec129903528623cb203bc08d21ca001484f8069216a000c22b8697202619cc3fb86c121d6265c4ca930f26b60634a3e94271f7a3f9c7c68133069601dc47d8189206a1524a1890ed1e590236002909f00d242d422b86970006404c417882d011a40d43588135069250c43fb87ef1e5a43ac2a4825321da4fcc4c94135801220bc4188005213e01a485a808d206a4e1435881f308ae1aec00183610b7a20ac2e190ef0af2153476888190f6e1e543d3868d1d463b1c84085170a364b1c7de82ef0bee3ac41bd8e2c811b115c8098673047601b404690ef2bde4fcca03408d80da404c11d84570d2e19cc1618211132a0c9c9ad843680d3000c4018005213e01a41178f2c80d343bc02e800307460e640348071011a09741a380a527c23d043df93d0811b001484f903500e2000c02e9013011a04d4840943b1ebe548c919413580e2404c339936521d61ce447d899702664c3c09a8fbc811b40d4038805d000a427c34b901308a64204027936518b650ec9ab90d91ebe047c14987691f1a0aac2354069a1de001484f9013074616f41cc839f0b863f9c2c1855700d240d41af897b0676114c8408c5b053243641478e5e80d3001484f800304ba01cc71680a308a6013c840405d849a404a002d013000a017412690c680bb00142fb8fbd00ba43bc00190130b6a20ac1cf85c30d5620348758323061e01a484085450a423ab45b485b90d0643640468817216902363c2867d059e2704367889f1d561bfc102406980123ef480990eb061e0e7c1918831105e16d42e18687102e19a485a85410a3a2da2002c00300d242d40028817218d00160018069216a02340028fbd026a4c3c4cb88f3134a017487784cd21ca090c25c82271ebd090e34a90130ce620c441586bd09a61d84a6390d8844f404c33984a1096e43641498706800b404c339808d00d242d464185350d16225486c84a1044e3d7c149820111e626943838004844f023403490b50a6a152a0a0c68d0d8504d6809818d101e43aa046c069216a01748778003202616d42e190810cfe04d40468f2d102e431c0a08fe72d2215a426686b7099e439481a8f8d1c7e3d7c31790db0b46203c2a241418ada1a54809867f0919023609a808d218e01d480984cd287643947088f5e826b42048098135218e11847968075099a4394a1d8f5f02821adc81a8767055a11ea0a0c07500d242d4a1d8f5f00ba43bc34a901300920fec0f59691099e3f9c7c6806302823ef409580ab113a23dc919414180065144a32812504ba3d7ca979034826b01a485a8117902e000a046d08100d242d400190130b6a0e7c2e1807504c651944058fbd064643ac2a2814080d3017487785bd07320e7c2e18585011a42040348fe70afa1544623903506be0cec758845d08be431c8e38f2c80d30234840805d21de000c03f8117218e4ccc81a86a300d2117c7968263099e4dcc7c6952f1ebd01a6004805d21de023408b90c70d5620c44178069210216142da85c30d0a43ac29e85190daa38aa08bd013210219fc0248003105e20ac34a845d11e2524c9a990eb1f7a265c18d813325c60bac4a580510a2658ec2e6408d80ba023435b86ab218e04d408b84631e5a013c116411780ba023435b86ab026a404c8638673206a43bcaf78243132e2654796930f126e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2732002c00b0006017c408882f0006007c030880510620e8c04380050d0e1a0c14c85c30b6a14f4415806900d601dc0388ffb20163fcc22f88ae80ef170c2da853d1056414409288ae80e301c414790a720de433c22f921a80e337ac6f3830b20ee117c856406b80d23c0477c818d2c223c82034c0691e02092477c4005905e20c404383a307320af400281f30cb6529c3708779110e0a6403580c900d23be2035caed13650016004882f1062021c15e87f9105616e433486ad0d8e001409a8071026a0e8c1cc86ad058e1b1c2e185bd0af220bc4188087105a01dc945808d00d237e46f28df51be21cdc47f4069849609547f7400587460af44158805106212d40028725023e12f414b400587460e64163829900d201ac0024087801259dc0434125a08240e422f8f008147028c7f7900b061a3e52051d36906160c3c7ce40718d06047a02fc00b00be0984a9b405f8006017c00f881100e20e7c1cc87f906ad01c600487f900e220c441781250316028c04f86cb0daa074cb3d418b80e216f42e1801b003a4f440c481d30af2029436a85b8824b1fe40388831105e16f4415882d0b86049400d801d27a206242bc85b90d9e1b5444681d10149049600480710146027c36586db0daa223433481d12cf101b6356826122c9017e1d18003003e017c14b88310b8e16d4415806d00de0474052809f009e1dfc59284c30daa1c9a064c249046a405a036c3990b7a072400f800300be16d406481b1025201b2064c04d2a5604a4064411f8ef21c9a064c025106220bc0528009010f1b2ca2d4061873e4c0a02fc5bd0732170c0258123292e029404f8233004a016403a807100de072402f857b0ff201840d4806d8c660782030c3990b7a07241cf835500c201b47e48fc106123e42036c06d010a52ec7d483091ff5021680783091f7101b61d18399058a41547b69041202e154415584a280c30e7c18e839906aa018482a9041202e3f242a8833b1d3501860308d3f19c205ac6a440619f8a51a47f0405f801220c41cf85c327a9002e00f8003073e002c02f826700e60184036831d28763ffc1d18f4f052e0a34689406d8016017ca96826680c3002c02f826700e63ffc82283092a2e3eb202fd53700173ffc8228249073e3c54137803b00160c7c860830b2a8e383c477893700be01843b9834c80c33ffc09a8de7051e0a340c5405f9e2a3ffc8228249106220b4812805f127a4fc486290bd010a1abc8448d470eee0a843af400b810e3ffc78a803b04de411412490890192018457d811f00da41ac33f84751a0e3eb47a7800b218a436c448400b80123ffc01d8831105e1ad43348689001642e208fcfff208a092481286230fe24312043c26f1e2a0e641cf80870ee602141ab408784de3c54a278085204a021c86240c99e2a422422c88072145021e78a805f1ffe4114124893d120622d401d8086810b40947ff803b208a093c4da8fd706621fc48d390c080db00240f98fff208a20c4417882b073e554c346831d1f5a19a43e183090d6a201c28990c51136428a00fc003003e03240929089010a3c540f5811f00de3ffc052943b013e08cc12e8f4f009e4094146906b00da04c4477893727e218d20f5c0851e2a04a47be80851e2a0e8c1cc80a504ba409416282ab183d0496064801f0006021478a84cf1efa133485e8fff03d606d481281250d3e54bc7a74085810a1ff486281eb211217147ff824b007636f20f5c2450ee5021681288090ffa205486090c521461e1435180850eee223a042cfff0cfa409402f808504d2092c0f583a307320b1c85e82ad27e2380457788fd08be4c3ca0f906b2a9a1b8c0c5cf4f12e242e2064c18b0192089c00188090ffa2054106820f08c608bc8579021099a1a548558767133e105a107c0030316007c064808504d2089c415882d1c6638d440a82428193062c00f80030b6a0324266820f00ea049409483f50c6607a404f804d0361083e1d18399058e089c77e82691e3a1d9c1568e050efa0a640c68de4840b1d9c3b490ab219611741f6412580ea50ea064c18b000603241078809102a083412384830856089c0278c5b040a3fdc80e908d0ed21af44cb8995261e24dc84b8c811e8e3dd409284b927590816241804f0856089c2e385bd0b6a170c22b8ffb040a1da435e8997132a4c3c49b909706da549449f42119ff60a3c102420f826a2054241420586de120a064c18b003e000c21582270b7a170c40487fd102a08342bc8205132a24dc9ad820f206242bc84c8c8115a2503ca3e8f8705420c9c0648fe0841f170c2de8579044e083c1084227849a09047f5420f840a265c4ca930f126e089c7fb901d212e32047a3820f1ee9089e9ad822729724082113c54d280e0d1402c8feb2876425c79d421184d2089c7848f110a9a38b20c5c0030ffa0844113823b048a062c77c8f251e1219cc34a8247102a4f0478889950a9a4d6c9ae42479e12115c40a8f108317000c11d8245045e062a122c3a307324c141bd92e8831708ec122836100060e8c415882d07ea223c3be837b07020a646bf8d65078a062c1f7892f13c627646aa42458006007c3fe85bd105620b42e188150af23b4c76883f50c663adc21c8ecc8477000c40a882d0006007c10882270ee608ec1178e35105638cc121c3f50c6638bc21c8e288477089c1d18f09111e) (q (ReplayFast.packedGroup 6 0x26544ce930f26b622d4100947d00863cfc7e4804982665212021c00903e60c2c7228f591fbe3c8403e81330066033404f4041873e007c18f805f051e283c727403d806a017c002801f0b8e16f42da85c31ff641043398251008642149e08997261e4d547d49553215a01c4aa381ff008224fc4b8803c808700147fd801f20823b8c01a805f001607cc35d8825105620b41cf86c3188e1a2c34690a7063e42b40388ea91d4e20dc40f87e10f8a26d49748e991fa6268473883cb0656376c7278289142900d602f800b03e6001400f80351ff64104832825100ea1b0c021899728f21212021cffb009241041288673261e04c4101804300e101d67fd904104a219cc417882b210a390c9e0830100e2265c971930f129604c428987c300871a2401ec28f214d00d602f800b000a007c0018035007a19cc021903920be094434b93c1132e26544ce930f26b622d49aa947d1c8a3e847e68f05009a01f404f909702463d0a021c075207a093434b867308e64f04a498f01132e26547ce804326b6243a03ac67304a2452c03a807708e6425408b80490ce620bc41592e3261e252c09882030a260c043e18689051e423203bc673105e16f441585c31e123c8472193c10602265c971930f129636d409885130f861a243f88f190af23c94382854d1da101d6128914b0ce601d484a8077022f265caf787f1213101de8a59095009220bc41592e3261e252c6da81310406144c250828306021f0c34486f5211901d603982512832452c339882f1056390c9e08301132e4b8c4a585132a2e3ed43f887c30d120502021c133009a0baa01ec5c70b7a16d42e18ff3286e1a5c7f7825708e6524c77c952d1f2900d602f800b000a007c03a80350ece133480340359fde095c7f9808103e61b0c3628997132a4b8c4d58077006a00f40218ef928723cda03bcff30cd6106420486892006133426790071ece1a4c39d40758016017c002801f000620c4416807500ee062c08b87610ece4e048264117a07206343bb904d0d261df408b9048831b0934418882d27023a4c82682af0d2638447b693df1e7d062e1d18399260901de35d826f0ee501d6004800b188e1adc02f81f3000a1aec00f88310b7a0e64415882d0b86094403a826f289e230c7198e352b9e1f846e7881f18723b9c3d389d51c1e32947154075800a094400581f30d8619ac62386b700be007c001807500ee01240c68203261e265c9a986930e7a1edc0c5418d800a017c00f800b03e61b0c35d807500ee311c35b80030b7a20ac41685c30602062c34786f3103e26d43f092e9134235fc6738d7d1872275441d418b84a250643448009106216f42e187f10f4e15f40a0804d276505067d88fb90d2a045a03bc3a320ee1a2411b828f0532346203ac39f0f2a0c2c18f8d4280bf002c0f980050d76007c00183a307320e7c02f8795063e01d403b8483099a1b0c267868f0efa0504231845d1e0a3fcc31e8f7106164c1410282af1d05050624184cd00ea017c3378ffb20ca42ac128846100921a4c7889547261e265c10286bc80ef000c00f8005001601d402f8795073e0c7c33781f30d760e64415882d00ee3fec128807102821b0c34590a7026a0a3c3b48de71cb2396c72b881f106a576444287c51c9a39541f588f882831aec842869709960dbc0a0930f132e1da435e4141a10a1aec2658ffb042207fa03bc07500be1e541cf831f0cde118c22b81411fee01dc784825118b642340c590910d26134c4cb930f13ad062e7fb8777026a0a3c3b48e568283118c0a08081099a021c78e414183e61b0c345808108c605040438f1882831a4c23180750ec61b8c0c68ef9099e094477684d318ba265203ad041092a062c22e80752072021e094945c80bf07cc02f9041092a414422e86c30d1a40e202fc08700be07cc0a0845708ba083c0f5822f046e1b0c20d8482846f1a34344906e845f11f483b420f88ba115c0f9820f0d8618f4346873c841f0024418882f09064254848868d270907ae0a084570d2607ac24190951fee554c1288fa509a64c549aa41eb810e017c0c6c3a30d2601cc1cc84cf0ee64c1411996b109a6265c4d18129031a19b43798b2509421c1ca1d808c831b0e6427795d903cd0506043805f03e63fec85686730282120c83286c3099a0124267868921563de485386930ec61b8ca6f89ad261e25120a0c0091ff6094433981f3106220bc3469553270a19a47d4836f21561a449aa876327d9021e0f9846308b6118485690850282419202fc1f31e223c8422b845d1e120504782400b800a1aec00f800307460e7c45e808704d6049402f818b001607ac77c8f111e421174782868d2aa626644dc831d1de23c64774829d031907ae1d185c70b7a16d41cf85c308c611847fd90ad20ca1a34aa9899913720c747d490a7053a24fc0c6c3090526379a0c5d04108c63c0202fcefd08c64082005c39f0f2a0c7c35d826b117a0e640058ef91e220c2c22b805f1e1226d41aa8ef50662382a005c39f0f2a0c7c45e846308b63fec842803b00e2551c00588ef136a24dca608fd2824b007c00288bd0d76021ca01411f9152585a043c01f000a1aec133953680ef01c422b806a80e3410418590ac80d74254185903c80c30cd47e2400b873e0e641ab90412042002c857405f9e4a3be47808399073e3bf41ab800b846e) (ReplayFast.packedGroup 6 0x7ae0048fa2836f00247c0419580123d6a0c6c0091f09062e0049046815b0024056415d801212c20a0c0092c0904c60049584824b0024728411780125722066c0091265031e00487bc810f00243d5408580124bd2040c0092af501de00494ee80eb00249cc407180124e12035c00902b9018600486688067002401940358c161f6442f401f8cde031ca58400b8976018480b4005a0aa403c18590e68007002c00287fb0005001600f8035000a1aec038806b04ce01d4a9b8efd08b6133c80e40758006002c00f8035000a1aec038806b04ce0e7c1cc83572a6e01dc03a8f0108b6133c81e4077803e00d400286bb04ce54dc0388f2508b6133c84c40758d3218b435d8267117a16141998807041a01d43b087770ae61e0a035c01f000a00d445e800b0b0a1aec00183a3073220ac416839f0ff6201c1ab831f04ce0b14035808100ee3db431882ab1c12381c7018dfb1bfa37fc2e983b503f901de1cf831f00ee33f2040c3a307320b141cf831f0b0a20ac41690171fd640b47b5830b0c62383470b8e191bf6384c1e282af0ba65542035c3a307320b1435d8267073e0c7c1ab88bd1112221c03a8081202e3fac816830b00d502061cf831f105620b403b90551eda0ce41558e091c0e380c70285d30ece554203bc333201e439c7c3830b055637ea03ac39f063e20ac4168e0b1c4a389c7118e21076a1da40204071806a0492020c5d30bf627c201dc051277d00d600286bb003e01c4137807502c60104996882b1c66000c0058585006a03cc3168e2f0ba656f40df8dce806b001435d801f00e209bc01d80751f661ac400580350f1901d600286bb003e01c4137803b0006002c01a88310b8e16f41cc882d073e00f403c84df0eee4e02038c0730082000c00f800b073e545c094831d1912201c051405f823a06fc97040418006002c318801f0016000c40387fb00be01cc01d80351062171c2de85b5105a170c038888700824e0426f407180be01cc2da943b2a2e04a40d881e880bf00ec001801f000a002c01a86bb105620b41cf932d04de0d343168135100e0c7c02f888d00e237ec70682d31bcd01c609a80a30a6a225427d82d080bf0e7c403831f0ff616f42e1888700d6017c051406b905620b46fd8e151c2e38647098059879e174c0db40458bb2149a01dc03b0016007c01a80452a6e1cc400580030c620e7c00f8807063e161400286bb105620b499680591c1e385c70c8e13069a17ec2e9861b0eee04d446389811c2a379c94b897480b31aec9968631073e201c18f87fb0b7a20ac41685c301461ddc02c834d00bf14d499185a30266160a02cce331c6a38bc71883b50bf6211a022c0050d76007c2e185b50b7a002c00180350ff6201c31883a307320b2c03c8041265a03cc01d839f063e07cc2c2882b105a042c08980590146011427c8e331c6a38bc6e783d10329016670b8e191b9a27bc7094045801214d402a85a321ae160a01dc00b0006201c3fd801f000a00d435d83a30b7a0e642da85c3042e09bc01d82cb0c62010608e94512876027c0d8804f03c215140df94f680770024417883103e6086433480050d76007c1378215042e0e7c0058003100e0c7c2c285b5105620b42e1873100761bcc345876f0c5a04a4a2884ff014615143908c8f0082394c72d8e4b1caa176453240418772322c2e9847e8077001435d801f04de002c0018807010e1a3a01ac39f188e159c1cc86b72d220d640c592e8801700ec01a800b000a1aec00f8233265a01cca33403da9c60d64114403b806a007c00581f300821b0c34680050d76207c002801f006a002c0f980410d861a341cf831f0d16311c01e805f0b7a20ac41685c3136a00ec7538ea90fc24ba44d08e711bb6393c61c83b913aa563c74f842109ca3a8479a8ea4807726d4623854903e61b0c346868b0102028c02a805900d6265c4cd899d261e25b445a803b1fbe0c2c7e4403b8b2200ec022830b219e3c84100809f02463d62022c82b008a414201dc03b285d01ae0f986c30cd61b0436286930e7a0c2c3b4904880b315244159003201601142c88957133a1da436240458f3235f2020c009007a00d402f800b03e6001435d801f1062171c41785bd0b6a170c02094370d2e0114035830100e21ad4334897d0cd6028c9e08055132a4d6ca3e843b1f82016403393a906a604cc7b38f8125f501c62e185c70b7a16d4a1b8045105e20ac40f868d0f86144ca65859080d7002c01e80410b86171c2de85b5286e011400f8005006a017c35d839f00d61f142bc8ea32d86207a035c009001600f402085c30b8e16f42da9437008a001402f81f3106220bc80786b50cd219ac21a40458a9215342a7900f0c8a3f02020c009003e0014005803500be07cc418882f0b7a20b41cf85c30ce6010434695530cd20c7434886b50d8215e44cb930f00d6383c7548ea3040608740228e990f923ee2035c009000a19cc00f800b00be20bc41881f3006a010434686692aa61ad401e804300d6153421a406ba07a0c247d24043810a4152020c009000a007c005803503e61aec418882f00821a2c33486b5103d010600f80050ce6002c01e805f0d760104824908d219e1a5c9e0830b132e2654987935b103e080ca3e80011fb610ec2a4864480830e7c00f831f000a19cc005803d006a017c020806b01461a5c9e08055132e))) (q (ReplayFast.packedGroup 6 0x201c90696390f922a0a186ca69146a0ecc1778025005e060c51e95f313d224bc4988a8313c6236c50a85db0f8a29f42cc850703c6189c2be42cf87ca21cc0f14233823a29a41df8a35076606441778043005e00740ff815903e600941198a9f07ca0f8c0c18a3d14a60b3c53e95b7152e209c1858a8302d63bdc4738899054646d2185c60b2bad0b3e0f98145282a46548c58a8306761f648ce4233823a29a451a82ef008607cc1198a5307c228f41678a972b6e29f418987952ade078a167c603077e0eccafa84512b46483a119c851023a0a841f381c1146a010c017801d03fe05641678a97146a010c017801d03fe0564adb8a7d028a467a08eca35008600bc00e81ff02b207cc012823307ae0f541ec818314a62a7c1f989f3059e2a5cb6c8a7d028a46541048a432cee0474155916a859f20a41d9819105de07cc8cf920f23ca46ec187833b2ba24a82119c02f003a07fc0ac81410ca6199495e85c3105616d42de80a3152e0a4c00190590b4252bc443947714ee2a4437e9048808700bc00e81ff02b20504012823303060a541eb92bd0616296418480a3059e0ccc02187f120250c2e017801d02b229640f98f9906663ee405187f11f790a5652c836314d108ce0ff823314b200bc00e815903e60d94521830d2312461c199830b231e0a548c6430d86ca290c0f98331066a46448cc830b052a465a167c1f303ea07dc1b1830914d23fac1eb83a6846707fc0f9823306620cd452c830d061247648eb423383fe07cc11991ad06122962119c23306ca0c341848a43235e46c414ac7f32bd508ce0ff8a5882830074017819703fe05641198a59005e00940cc8141030607cc14a90151fda3f1c7cd833b061e414c82787f120ad0a560f9829506123efc1988fe8852b3e5c1988f8e846729840a0c397033207cc012802f03ee05020ffc01d005e07dc18f831d0f72056a0cec19710564af20c2c7ed28dd05061aa8127830a0d5a07fc70901fe21942d792e481ff0e5497285b30de103a63f4834a815b0d8cb1a40a9842a4c9201dc32918d631c437e8c728043066c0ce80330dce5732000c021073a000418e402184ee0a641ea83f700024b3c19282771ea21a2401d80210c2a019c0548fcf015a037c0898119299902a608c83250d12210c95e8fcf0dd21dbc2058725036e03940f0406785960504162402180020f541fb8021206e39c2010c27705324b3c25e8001259e0c94344802107aa00ec95382771f9e0fdc39286550dd25a640569257100a09ba010d2cf016e0f5413b8f5100764af47e783f71102222c38a8125274e02b408c80df288a0a6465b8c3b0f2a1bcc420401f936e2602000c27700760f540008fab27120e9a000c2770532014401d83d51f9e09dc05686f30dd2023c7a8800109821a2c238845c80030f5401d86f3011e4a9c18c92a904ee3d4495e80511f9e02b41fb876f03520a0c18082a10c66049c25e8b25004203a4238844f288602a43ae82110eb64c1411986d704de19aca98815b03c2207c28981b30fde15240ff8af900ce47bc8f991f122de007c07f80012616106431f8941137e0b3a00fc8c1118a26f44ce801e80cf10d48b88067052a03fa0ffc39f086a47ac8bc81ff00ce22fc477439fa48648fc8f381ff11ea4c3c1cf4457894a449a1cfc9bf132e007a12bc39f08ae095c12a910888af0e7c8ef825922090e7e12494fe80770e7c41583a310620c7c01d8a0f052e1a241a1859280770e7c18e831f10620e8c41783d508ae00ec16582c50f6e01c222bc457073e0c7c3ca831d106220ac1ea83f728b22014a5587b70f720234236846b02a2052c23981f308bd11ce1d1847304020b12239c831105e0e8c0388201059511b6418882f04ce57ac10c806088d704fc415846b27064cb2235cdf71f8636ca233c2cb294e06da22bc39f063e1ee422b446384ce117e57e8ae888bb01c4162445787aa0fdc0eb8457073e0c7c41883a310560d0c40287f108ba283c2ba829688bb0e7c18e813f063e20c41d1882b2956117404694fb2812048c01d815b2a7e09bc011944288bb1e544158cc11f86349222bc39f20090086010801701d1114e3f0964888a32c3c0dd444d8e463bfa21dc27f2da510de41582b680d701ac431442b8bf20b4220dc50f02ee15f220bc029004600220a9c7e90fc60182070c5f302a60382204c4970e464adc07284e1138e4b521f6c5fb0b9e228465243eb887e5a6a1b7c7d90f4a0cac1a5436d875a2cd4013435f91b64a5c952435d8a821cbc29e434d97e6129a1a5c60b10bd0d262f995b518a20bac6d643478bca1814ac087b125321654a75805508cd0d1646d929726ee4abc41e43398c0e1794431806b10c90cae3ab875100c10c56307934685e7212c2d785b710c64af40ae42ebaa8a5904972870f00c101ae35792e50dd201aa0b8c7db139104b6096832b05e623440b842d18b9e186a161d3770a661e2215ed22f24fe0ccc90c42b98a0617e42ad4293873e20ac18e87c28237046c9d6428d80a63d24217868d109d0026004968485130024b64426b80123da2131c00926f5097e0048f6484bb0024b2c425380123dda128c0092881091e00487a6848b0024a41424380121f9211dc0092c4d08de0049472845f002477342118012522a107c0090eb108360048e80840b0024321420380124cba100c0091fa1) (q (ReplayFast.packedGroup 6 0x76c0e6961d14a6095c5ca8b8117160f3c06142578cc2194c39283c704ae1984329872503e6304c5e68c01018717440614257878e07cc53b8a89153e1774061423383ea07dc41683d9074d063e54b81f5052e02dcb5486f30da228d2064ca4b2d5202b45258a6901920ef411981f5052e02dc37987190e36095c50481f3003a009416b8a2d143227fc1d785dd107e063c4f088a907de0d8404f826484af07d42a38a350da22a5a064c0c9046508f641583a68467294c16d8a9081931bcc38c871b0466294c38c81f50a8e2a5c1e08a35075a064437981f3104e31b448589d513be0d8445380c926ee2964181830911ae0a8c15391db0ede4752119ca19011e07d40fb83a7105a000c1948a09031f0b5c51689ff075e177436e883f2bd627841b08f168187231c3be805c815b02b452581f303ea27cc534830f034d02b652589f303ea151c51a81f3075a030c0c78233078602b4af98931071e2a5c0fa81f710560c4cb5482970de602dc0478115074e0f8c5e9423384ae07d40fb8abf046620ac18996a9052e2b3437980b70bbe023cb5d8f4a84670eb40fa825715ba0c34562819d87b6593a0c7c3ad04ae0b8c11e8ad720ba063c56e8233071e55a2061c2570186290c11e8a3c81870d840fa854707d207dcb3b809b000606742d480c2861f046414b4249875a0c3a11ec1f50a8e55fc19e82e3047a303455d95f320ba24c41c78c12847b07cc1b3823d04920da45ca8feb1fd24aa45bc433d85c607cc19e80ad07b60d841b3823d04925aa457e8b8f0ef2476a056c0ad2be50cf60f981f5058e0b1439889ba86672bc46dd41158bbe3d2a015c0250056071408a4329878a0f045b042858b0e59c2113c3bb06ce0fba0ffc795050902a61b980a8833b0d840ff40c983ee0c7c637831c815b24bc94989e30661028e1d78f1b107900860f980c906c200843ca89f3015a072c0ec838106f62034134812301462a240ce8329044e0fbc49892972cca2a5a056c00500421e54064838106f60ccc3d88a6914b2298451a80ad14f90cce010879501920d840028a691b720dec54b8a61066628d219dc8e307dd0cce4719520866336eca5b959886530f0c1df8ac4852b174c30d4285827e4a62010c005004229a212bc1f303ea0f8419441418a0e1664a46402193e603241c0814106f60d8400286610ca60074012802f0042060c0f18a89044e29645308a3d077e54842fe892f1262114494b816b1506095c0af8a7d194a2a5c62885f3109e21ec5c9872884af141c2cc830b2c622a7a113c3a907562c5a010c9f3000a089cb048020844f07cc36d812904d106d600182b6833b0014534418f87c607cc0fa961881930324b3b95eb091629ba073c5f303610326b3b801d004a113ca9540c3852a2982051c01d005e2b2a048c5fd011b0ee4197402180422c445a282e116b100860108b1f05b62cda010c2d305aa2e92002c02106fe023400283d30072075c4f9408d800a0f4c530406993c6235c1538858804300141eb8a3d004200141ec8a9e80430014034800507a6023453083bd14b220a40c98020811b180c00283bd03e6279c47381bd01e60ef442c83f300b901a61ea8a5280bb0abc156917480430bbcb118a4a800b0084002838300d201740488ae880bb0084034805d028200141c18379011a02460f98090811b2094415882d15e62c245868b0315ee0ed42e982ef07963b948098285051e235ca08406987ea001602e8141004220ac41683f7110e001406195eb031e2c245868b03160a002e2fd81ae800b1984329882b0e4e000c0f9801d03ee20143fc86df06ae0324046806915e62bdc05180050092002a034c06905be048c51340c983e62c5c5748b1d06ca03247f7405d83ee01741bf930307ed024681a82352025017601080c301ce27fc02e888706fe0244b7d40e786fa57aa061c1f3044e06d47ff405d804220ac330865303ee1c9c048831f06fa030c0f9802526e6290c113805d1ffd030e0468a4a8123007401781f706fe1ee471d831c804300840ce801d005600940fa81f7074e030c07785b7011e1bcc427884d100a07d40fb8021074e023c379819d003a00ac01280c301de21341fa80911602095c521402181ce008218cc5f90c39063e0f9846281cf07d401281f7074e065c0618091803a00ac09180e680430cc40f9801d03ea00940fb83a707ee030c18c95f1004202dc0c7819703320074012838306f20dfc55f8aa716122ba40488af715e60edc413878904e60f34433433183ea07dc1d383f503e657c4b3b8a42865304041624241a3a209048fb4319803a0094015819701ce030a189c7232d51049e1bc812685674c5c9ca412783e6009401781f707a6049c159430f86c60c361c79526859f4a5c46d83b5122a54f2159c1f303ee2ca2119c3c3078a2b8a0fec09f04d1050627889f2823b1ec49f2403983fe00e452c40438b9e07f201cc043005e00740ff8159028207cc01c92bd1fde405c0519059100a08d4af58a428073047453483bf146a0ecc0c882ef008600bc00e81ff02b208cc1678a9f10520c341f08a530072058ca90892f122e0cf446b403994a60c4c1048a43056600e488842b390520ecc0c882ef0632467415991e3028a27541878a7d254248e43d88a9686331f2419d8a8323160514afb8a7c862707cc8ca91cf028a0c3c53e920b0fe2) (ReplayFast.packedGroup 6 0x11fc0d9849508f90276253809d0a45120e5fc939d16dd11fe51f81d313e911f623e8a7909462a6424184f1146220a4301847e890721b427892eb05b6282a23fc5df032610041ff89250b5a27ac4ac84a52b322a82056c3e3015911f623f8483075e0fec1ff847d095a2aba23ec3c3032612d437e84b708fa2f5225bc2db05c212d437e8b27169e55fc50d44b585c2064c20083ff2ae6180c16d84b514362f545a7957f164d12d61fd83ff178911fe1fd83ff159e11fc55244af875e177425744b185ea42da257c3fb07fe12b637e892d1ddd07fe1e283af06da07fc19d44a587f60ffc3b284a6894728dc24ac1d913e912361d795f2890b07744fa447d8c0611f2241c5e10bba2aba240c6fd18d911fe37e8bc488fb209c20083ff124a55cc4f5876510b1118620083fd08b705ac2ad896f11da3bda22ac4e314f1112630694ea84831624120443b8876495422a92688877118422d924686234a4c4f1833281c3125c18880e1032e17ac41585cb082e083c21d850b006607ac0699311089200aa23dc4af0a724c8a23ac71910d656d2238c1830bda065c21f847088e7060c30485ed032e16642838579278a11c622380032856127424f800488db0f6cad2446b87761602231c5d12d4500de1ec85ef006d117e1bf96d9014d116608082c887cf1d942c043a18f922b521cfc6e929e90e5e344802f8dd600ca002c005005d0dbe002839e869300141f34037800a00da035c00500d50cae002832a82a700140a942eb800a0baa184c00506910b1e002836e815b001405642b1800a14aa144c005051109ae002826a84c70014131425d800a0972129c00504a509460028308848f00141284245800a091a11dc0050b1d08e6002824484670014119422f800a08ea108c005045d083e0028210841b00141074205800a0832101c00504090806002820283d7001410041b7800a07aa0c5c005036d0576002818a826300140ae4125800a04c208bc005024903360028116818f00140664087800a031a042c005010d0206002808480ef00140404061800a01da019c00500c100ae002803280431e2c4254005804208e4002402194d2008416e802a8043290c0108239850600aa11bc7d91e71082e158920f23ca08e489241f382c6502a0f2c3e1047900be1238462804b141c2cc93ef1c7a15ea00ec1e50e9e060c304801d005e0414012402f8a0e1664164802f289e0894a75402f859216643f083db27de0b2cabb820b07420e8c01741838a0e16643048445123100be13f9555032a091c367881e804b141c2cc80250fc24f14001802e804b07943a78609004a00bc1cc83a3058d00be277801d02160444017845903c100be28385990c12065c2f68463010a50ac26d853f093a15e448c897c804b141c2cc944f12323d5a00ec4590e9e141c2cc8609005e009400e81f3294e08dc164839707320f54082818327de15ec26c85e72859117610b8111059107960f2838309de1164b2d41e58e9e117c16482170db657ac22e87e10fba1164235903b0f0213ac27784f3048e221c00181e50b3218240cb85ed27ca4becb2a446b8db611742cc874f0fa657ac22f877d014211b441184ef0de6023c16482170fc21f7422c860908d611c42f6965488e31a240c6806709e60f540f2446b8a0e18242bb92fb09be4c7429f849d12fa3b1222fc6db08ba116428385990c12041422f956701421bcc23684ef0992023c2e585ed03c1117e088810b0db657ac22e87f108be118e2f6808527c9117e4428887020a11640f2445d8db6116428385990c121174418903b093a1bcc279808f0b96117c3be882088bf0e0c2f3445d88b218242cc93ef0a0e15e4223845d0e9e00bc00e82370305117628386090b3215e4222844727de1b6c22c8247103e20641c1837b110a4bec9f285ed03c511663a785070b320f844d0811309d642fc0be817708ba1b6c01094b5059657140198219073609fc12384590f26206403084250efa1a3a22cc2470b3218244da87d309be1164030445d934258b428385990c120894a5a4459884a5bfa112d44f044910d62f7884e8853018c055889688370becacf42fd8faa0bf41ac44198bd61ec443d884a882f142402d40a1814254ca205c7b120c50fc600d801703110f9e0cd808127110f1e1e285fb2c150e7e1ed8277058a088441592cf0102066caad4365887e51221aac60b0fb221a41f18862846f0f6c11b422f86ea08ba149c82f05250ae62c382b8867b1164252420b8726082a07fc86b01fd04762f5811c8673183420d43298036105a028c3d30ce10126028804886270dd45b943118bde1eea0c6c395031905c64398170861f1c44791430d876e0c42184c82b1f3d070e1d081c2846f529c11b42ab9e8a46da117c3db045d0a8eb39842884d708341354257873a4b7a121c3a9123508ce1ef824283ef1a0c966418b86ea062a041c10f010506361d1818c80d70f6401bc86f00d600da0fac8692b6d06d6435902e831f174c686412787b221d416640c98b2e06d2061c4ad0c3502b6436833880731c8c9fb402b9496198432d81f303ea07dc05680c92d520a5c379808f0466030c38c823d0ebe0fc41e983f30072049c08c802a824f01748c182ab243d00e60fa8a091686151c01c40c3ad5207d414b818f01b2039406181cd024d030e33086530e4a1bcc047823303e6)))) (q (q (ReplayFast.packedGroup 6 0x80c0508862896f003422d85d508020ff445d85588967091440d86cf2aae00ca23ccbd908f22dba255c82b273a22cc3d985b10b5e1c4c38482f302620e4c3c9885f0e8a021a23cc45b001a176c0a288dd12ca11e2251c7dd0fa600ca21bc5072c61108e39f80fe87171084211832b09960804a5e8f38870b21a4b2242b981b206c209bc6df070903ae30680cd0391003622a8a8b001a28da014c43714fd0036014800d13ea072c2fd882914fe28fc2e7838a80532a8415c800d1532006e30785f31056065c434824718a256d43b682eb0f4a1ebc1cb82c70b961444014801b026e039c5c680ea801b0ae40068a9903ea2a82006c2b9001a2a642fd8585005e4d0c3798a850b1629c42708a79069b0fec1ff85d1069a2d2a017d343105617b40cb850708e6060ca1595d50fa600ba24ac50708e611c49e3969a886f161c54242b9857217f441385d30717064c064c3ff080200de2d69306801b28dc01b845b001a27d42e9882903960e1c51f400d801a032454242e5adb6079a064c03708b628dc17280c9039a28fc4148197071610dc1c385cf14fd0e2e53c88290ba20e1a064ca3705ca00dc22d8197039a2b7c1c58bcf10520e1c06485cf17c90e2e01b819308b617ec414840107fe1744a7242e5953200dc22d8a37071629ac172882b032e0adc2d2813f1302258c23c840916560b842728be088f30fec20085cf0a490b962fd882907f610041ff8a790ba2185c4bf89810b5a24a425386f32b6a5ab4172880720c10e2e5358479146e20ac22d8037032e0e2c15b8b930fd6039c2f9882b0bf620a40cb83fb08020ffc24a861b29ca26044b184a32d5a1e5429184c517c1128e1fd83fd098212cc830856320b50e2e01b83c508b611e451b80e7016e17ec41483fb08020ffc08e838b051a186ca729551071a41844c08807102224a4b5690670de61d9c2558d8688f328dc01b847908b512562e78a1e88f317ec43d840b0e2e0e2c146838c866b136c2c141b58be612da01bca37001a115401b8aa1066a11e40da8bed024e2e820dac8270ba606d45cf8387094506d609385d3104e10041ff8495036a2b1a24ac1270396284a23ccbf5024e2ea219aca99066a116e22a8a8a866b0cd423c84af08b61f6424a88b910e2072c5144495ab562b6223cc33508b611e44fd84e7159d11e626487d91e7222e443883e50c16174c4168197039628a41708a050fd604fc23c962b0de603943f585f1032e125c2e584c32bd20a74287805502fa01d223cc3fb0802276c4b285250929116e56981cb14450e1e20083ff036b064c2fe94e4813b143c0bb814b293d00de0cb845507f610042f9809d006e21a443d84d3180a2f545fc8c0f036a2b94306838717d2173c26c92b705c22cf21c3c82b0a0e1ec49a1859908f106d64158197036a0adc5f441b588aa30142fe83fb0802173c168898112c61494518813f172500de22a83fb08023144adb8795006e30145f485cf0a46258c4c084550b4a301201bc09d006e12f45e086bf036a2cbc1708bf0806f56dc04e845509ba0e1c2e7845b17da00dc5d0438798a256d434482c718a21e5420083fb2b6e137429189631302591422a838717d912f662884bd2b6913765de8bd9173600de3058036870f0e1c56944d390fe21a45d6409d88aa0fec1ff809d10d230142e884dd17d24d0c37984d3094d13762e883fb08020ffc26984a70de65ab426cc7950a4652242d244d39252370a04ec4a10be61154ada8c512b6e1bcc3ca89af08b60274b2284bd15a62fb42fe838c813b128422d83fb08020ffc04e8be8897b1a24163447f8e8a00d219ac5fd0669116e22a838b17ba175c5e3438b8b9e17445de433583260ffc20088270ba6244c4c08294801b11545458a37001a173c2e885d314fe29e454c87b12db2102c95b8a6b15260b84526432782aa05b65c981e6801b115454583fd080200343e2816c801b115454583fd080200340b6c5591146260cb36400d801a2a641938aa110d205b2193c455151617e441484d3057328fc0e589f482db115454585f908020ff4b228a3f1f260f7c22d8a62801b00345318455151617e420083fd097a156c0b58335147e07341c58a6a801b0ae44138455151617e420083ff064e11fc26c86470026003432081b302da23544e587cc897b115445d8a8a88ff115425e8a8a8573209c22a8a8b0bf20fec20083fd0f92298c26e8a7f08fe296c1ba84f902c60ae44b489630a4a148c09f87952af113e617a845515160d641ee84d3147d137622a8a8b104e17e420083fd1626296c1da84dd14d60f1430d838b008255444bf83690de6259c522855b02c60d843988455151617e42698a3f07ba569452a835905a60e6c14c8a4c89a710041ff84d289bb115454588270bf210041ff81cd09b328fc269c19329c90e2e2e983af0715132e265805a871b0fec20083ff20fe41eca72438b88020ffc061838b071a5392265c50b036d13260e58a1a898b0b84595406b8bd601aa25ec3fd080217e4b5b44bb8c2600da25cc60f006d12de307806a851b17cc14680e700aa0b94217868b2d5912d64078815109512b61ba9578894b10041fe855925ba10aa251c1cd15a51216a1d945101cd1156242845514d511f62a88a1488ab11f422a4495856e287a0ffc5e103fd11fe1fd8401194a1e649b3447d88fa13bc549447d8942) (q (ReplayFast.packedGroup 6 0xf22ffc6cb0876309a2fbc5990891179e0df81e6862f1fac30a81e71f96052c0db420b862e082c40b88010afd17362cb85cc8bb31ecc95b42a3938e0a8a2ebc7f10ffa0c822e6c1c9072a0a5a066c17d019a01d405a444b82a21322068c0d1089517162e985d11b1116f66b183631aa113260be8177099116e640b837b087631622dbc5b10a1e28822d9d323009a123a2d6c6c90da600ca1a7c4450fba15fa0e0cb230b3211cc238819702ee05f40e081bf019a0d3c03a80d125d910ee21d867a87d7125c30685ad0a1e172c1f580028b5b18342d48149092e4c8c26184cf0e421c44251857e8b53052424b84e10006172c286850f2646130c39087110066111498886af0afd15960a484970c1a05dc0df815f2646138402684c300064c5c39085650b964c44007850d0e62083c74588c70ba6173c76544cb89962232210c507048a128c21096f88b2f05f40df80cd0b2b01d4a29402f8b3200ba2c9c60d09be4c7424f81b10897037c066421f8896087c35c429d84f60a722c8c50d0f25163e06f829e8b13185427f45758752585a238c50708e25a6a297c0d10a5d15ce38c92ba8adb2ffc2ad87dd0e8e147a2adc12504d61b3c99f44958b321252008c9e3142a4a4c30f96652c5612343c2867529b600422accebf1d76329474e40a386c61e6405145578e9a3dba2a7c075074d153614b829f0d0649da2a5c1b702fa132606680750991151663b82d718a514fe63d8ca3193e32742fd865926724d1229dc37d27cd14e63e285ff059114de2fd8d9c802f008c00b815e8a6709dc9b8401bab6e006a09cc139058903fe3a680ff2b4e16bc25f87d70fa214cc04395968a6b590409844a98ba21634206861917e612a2299c13110c114be06f802a841b21a4b2082eb2a8a08343eb88608a5721a41fe45278226019a291c71f0e1e00ca290c5d10c491476af48f38823f262c1d4811e8a371bcc800962a8a330ecc0d245178bfa2d2a288c64f0cb90e2e379901a80b720b4309805b0a16105c1f2838a89f321dcad344d989b213e2284c5d30c3a4b64ac745058db6206a214c3c5077e3ad2003c00708510b0e00382c2802b001c00a4011800e004227cc0070c911376003941e89b3001c44e44d5800e224a1eec37b13c9070e1ee94d7038608e42e383a326fd119e13b83e103321c547a890bb022e0b2c233814b1f9e0bdc2e1966a89a73f2c17a83752af252b419482530316034a265c0e5207d070e11c81c30993127c9bf44c58db64ca2260c3b5065d12f64438908896f001c1dc83d10ba61874463897f1302278c94b8a152d8220fc3c2869b0cea1be44c744af9246347a252c2f51405120e7c190a90f2a06a4470883888f358049834469910e0e0c36d878110361bcc3ca935e88c30a5c0d48b9088b726b4a6f44558be62e72101c60f040510f643496410407218c3e88202827304e421e444d90de591221ec07d031110261bf8000880357fc4c043ff8eca5aaa1fec76d05d50fee07a838991b64a5c1c4438d8be61c8c95b8497081203943f5853b09850e2600383bb0bc24ddc0d28eef025600fca9c438787a220a40c9929313c651ac46b434d8bc223644ea843d18d9045613b844c819325fc5a5403797be2d2a014c5df07a204544d4925e8027239c4f38a1529c21f140b18432801b221caf040078026001c0068b1b10e21f6479c886907fa0e341c4400d87f6032422d8461006e1f14014800d173611545cf402988b62e1422a8b88801b00341d68029006e1f141fd838708b654841b1840108aa2dac5f28869069a12ac5f0434d80520fec22d80370f8a00341d683872a420d8c200845517ca131422d80370f8a100422a83ff07f621a41a686bf177911562c384a4869b116c1a684b70de6161c4598b6a88030ffc01484bd08b62fd45b78869090622cc2f786f3069a2f021ffc46908b500a61fd845b08d200344138028806f001c006845b0baa064420083ff11723ce4434887107fa209c01b80c908b617e45cf8bf10eba1152230c45b08c211a62fc8a8488c30034003957d0fb63ce4868887107fa209c1fd802988b617540c8840107fe00a4a7243fd981203245d4875d05b62d721fdc3fb03ea2a621fdc3fb07f9115616d8b5487fb0034413845b0baa064420083ff150a17e401b43fb800e032458d887114d60e3654984af05b629e4a5f8a54870f20b40038199001a116c2ea819108020ffc497838707120e3454c88270b5a17e4542908715260adc2578a78871b07d41c34389819229aa1c3ca7f08b60034003893512b60e1c58d8869153224c494b92a111b64ddc28e85a4870f116c006802912f22a12003c007147d052615b84e1000503260038a3f03a227d2003c0c9104e001c54c40c9801a064422d85d50bfa0322009c4bd1541001e00381b3097a00340cf845503c6049c550400788b6001c009802880d7183c0354007800e004e0d9800d033e115426a4007801a116c2ea8387071217f430d898111b6068c4b1897f12ce20cc25e8647080219041fe838d08c215643e689c5119626f400385db17d22fec5c24007801a116c2ea864707f6004c00384010c7605243ce8522871b12f4006845b0baa0ff45fc847910d24e74459838d213a42cc234931a897b116c2fd800d0baa10041ff95c7263d12de22d85f9096d0b1e1639505065502861ec860f062a) (ReplayFast.packedGroup 6 0x8bc12288188b2b16c42d78918861f430c9e8830e8b2758b4a8e459187aa09dc2ce8591277650ec967459190222c022c7c3b51b7d0e3e66a838f1b4915ee029841f0add153e36f826e85ff0f5ca6b817705fe153a065c8e72526236c94b897f0195128e0df81e0829b0fd400b404f80de4b8404f860d01c6013caed87110e4206fc0a6434f853e0a5c0e2839b0b2105361a784a302990fce0f083f301d515be940829e8adb3e0c14b456983c206fcb1c41f7870607dc0df8b0100de027c025834f052e4fd41cd90b683ef0f5c306838310fe221c49c81c902fa2c0404f804b053e4fd40fb94d884570f3c2b44229a5d25674aaf82290456424a2b4c05d118d159e6998d291a7a0fb469d44c7898e1e022b2c4c70b9508fe8a3823f24310e66699858d1a5d0ade1c18ed70dbe44420afc4970c121fac2f8819707060fdc1ca839921760adc0a8815e87fb189467841ad802e57840e695c129da0f5413b819707fa1fdc4008297035a06a42b393e50ac9159e9dd93728acb162421f848f1e920a622b1c98905310a7632b875f038a0a721fec54b0c124f141fe8003074d15866d38da91aa213046c5455f8bf633d22a2ccf50bf615122a5c5c30f220e9a2a2ccf119e633a42608ce08a7f174c2e88e968a3b17b42cc8507032e182423994770fe23d542a044d78b061fec2bd435182f201d41a843fd8f2215e42be844725f90b3697488110ff21ab4b23857e858f0b341c980350fb2590416383fc81f30eec4f380f913d5132e3d9831e8993182cad344c5875e01ea258c18102f2034223dc381098911be29188b284d7060c13542638bde098a225c59900ad110e2cc85070bd61ec408e9343256e49aa210c5990fba10821f5ceaf1db6176c6e443bd90f61afa1b2c8711635079613b81e4867321a458d43358cda4cc2116c7192dad082e38c964117961e9413582050d8e1e020e0ccb318823244afe8cba836332346578c3d2bfa32e20bfc1b701a105460cd9432829b0c5c2be95b90a1a071200bc0172ccd03460a680d50055015e2378c2a802f005c3ec847300ad02d62fe85be80af005c0688151016a015c30a95ab02fd015e3ec860b0c2a015c2b781e7105a065c79c84d72625015ead587d90c1658a42bc805701ca13fa02bc13303ce0f9479c80570eae015427f81c52035054600b80d1016a56ac30a815102ff1fac27f415181a2005c0d480b50c2a079c2b095ab0fb2185458d8f390eae0a7c14b839b2c1a071427f40b58c2a10fc0f3859d0fb2182c1f280b481a3005c3ec861503ce0f9428e40b582fe034419c81970af250fc2d881b1037e03340a896290b660bfc10540578a96080200bcc3500ae00bc00b8057184a172465396ab0e622f6c618873725e6307a02bcc350c2a015c0f3407b878a25fc7fe898a80af015c0e08c33045a015c05a801718fa0ebc1b283350fc224e40bf9449067232b403d80410a5e238219ac01718fa015c11680b5075e0f142fd8cad01860a8c19a4365875e0f142fd858515aa010406187c50de60d841518335127205fc85b835b00f20e6c17d852f05350cd664b83ed19090a8e1b18c20845b18540f380570bf6005c63e861d13024a5c0e083ea80af30d42e480b5002e4ffc63e844900ae32b46198991131622a44c09297078a0ebc838962b07de1e5437988ad0885015e22480b5002e4ffc1518c7d0c2a327464c8c9b081a163419a83bd0f8a494c1b2888d00ae1df42c7822c88930dd425843bd802e02d49ff82a3193232742c68c7d19260cd453287c50e620d942b481bf099205442c94365813a18345ff93ff134214fc2ad856d088a04240db810f0b06094c06f934c826f31246528c42816b185461a81e70b3a0d9405a8c25078a30cc2ce8615077a04dc446842f8db210e209bc3af085e24c494b96650f2a206409b881c885f0fbc1b088210dbe306c1b48c20877b02d461283c50bf630cc1d7859d002e31f430a87c510ae279c4f69297115258acb3283ef0de61e541de84eb11190ef61b0902b183639c421740b5984a005c63e83bd089202d21decc25002e31f41de8449878a17ec3e288ce8887308c1b38c1a885f0da42a243eb993a32846528c86816b167405a80d1089658f40d840b5867218340e4857f0b760c5c1ca84430a5e06c405a825286cb05fc1b243bd813a16740df857f062e01ec29781b102a201d414b433591f22b541e58c92862f16c4a88430f885e123a00bc38d0c2a005c0f341c58e421c44019414d8b2a00aa00bc1c5029a005c30687eb01ca17c40cb84e100060c3c98b85a8861f1384001814d0be2065c24b8562838b005c30687eb01ca3f2c0a585cc829b1fac0728317029a1fac0e280170c2a138407285f1032e00f46568c35061e132c2b24317802e138400185f1032e16142cc803d186a3b54187c60d03920ef4aa887312621082e80485ac838b005c30687eb01ca3bcc7e5814b007a165c0e483bd09c24c4465687312aa230d20a6cb23029a165c224403d8ba6173c6584017871a18540f38317002e18543f585e701ca17c40cb83ea802f185400b843f000618342f385f1032e159c2af8334802f18540f386150bce268400b84e51119005e27086150fd6179c2fb8317002e0714306800301ca17c40cb849707d6172ca28847b2bd21434adc830f0e4200cc2ff93710736306c10582290b72))) (q (ReplayFast.packedGroup 6 0x34441708d3882bf0b4c66041379a5a04dc19c8d671ae6345c2e885fb0c3a260446d8b491992072c6124137867204dc00b414d90f6082a09bcd671ae6174409ac62509e635ba088c2d51a2d042e04b85788167072c6e340a39a7634cc69480a31a5502c62408d38811734445a48cc281070b4c693407985b6369a03ac2db1b0d01be16d8d5e80c332842848c6680a70f9406b80cf023203aa027c36500970b6c66a4049a7f21492022cbff0f6e00ca012c0b518ae3a12002c615002e0094022800504ee5704b17859303c100160128005002e185485f81e108aa31f40228017004a09dc1ea8615217e078422a84c9189a0d0c00e806f1869001600b80452bc2005c01280450c2a012408981110216182448883d507ee09dc1bf95c10a9639c400285550936506ca27864b0caa160c39292fd0479001600b804b004a0f5402283f706fe18540f092eb189a244413b875b0eaa16fc0028c35035a013c62f4049808a009430480170c2a24441ea83f704ee4e9c0d3875b07aa0dfcae0854b2aee513c0454045802e221c00b80250812011400b80250c2a012443f891100ea0782024c60902262684b1692f30eb61d540d383f5039a066428383d504ee166412292cf06ba01242da85432c86106c02982c1103d011600b80250812018400b802507aa09dc43f803d186a17ec022806f8c3a013e4bf89812c024a5c09b4045802e21fc304802507aa09dc30a81990b260734089962d0a960e0c2d9859100ae029c2c4844f087e4f142bd841b0fe23ea47ce8fa11f6a486c7ca4025808a02cc30a804f00de00940f0406f89d6060c30485990a0e065c2f68b2309ca01bc122853d0a8204d49ec842d0d0e131c2964025802e02cc1eb83f706fe01142758017008a003400b80450166013c30a83d707ee07342cc8383004a029404180790ad208bc400956680f30f5c1fb80790d9e2034135877b10024c849cd40798306166426682ff0f01017694b8078809f017400b80b3008a2e1c30a804f097a2ffc1bf8393072a4f9c8029621272e08145ff82290ab61b1c3d1405d8c2a05340f08045002e115401e80b1189a02cc61a8c1f03520f3c0af96cd07ee554430d87c50e62260494b81372ce257740b180f300ba5a1ca4741a9802e0e0c05995e1007a02c46268c35183e0f3c0af861b13024a5c09b95dd01e64284115415f808a13ac656414d802e073405380b3002e0114af083d707ee0e0c0e680b109d608a41058cad00ae5b540e0919b183e0aa41569550826f04dc62540b3802e221c02240b1802e3f74022409fa43208d48fd40258c12060c0124045808a307c16c8c3080f3547c9474045808a306a03ac5ed08e614740378420809b1cdc55a40259f660092022c04d002e0114aca82b680df20c4a50404f8b9a14ea026c589002e01141c183f7072a185459d846102bd012e65396d918f9011602584e10089012e0258045002e185402683d306ee013c03a87e128965274b1784a2809f1f840df90b706b60bf41cd82fb00f20874b0d82f0809b0134025801707ea01bc022812710fe4b8402781cd0b3250ec40396d5186a15b40fb81b0809b005c0e4801707ea0992025c04509c2011400b8615009602c449c821b0166027c0f0804d0fd502ce1bb83d3043a1f8425880e304de20141a740b180c2012c9748045002e1854a1486b10a5e0a72030c127002d017e65c8c4b2b3632ea025c14d008a005c30a860904ce012c40287f90a5e0d3a025c4450d4e4c42022c017008a012c1bb81a900be01d4ab8806f0161017e02281a900ea06a400b804b06ee018402f944a80c3000c02281a9003203cc00b804b06ee0f4c30a826d0ff20d5c1ad839d02c6018425180b32c4a329c0dc8c188353005c025837707a6185413085890132025448881a905660a5c1cd83a306a21f841ac42b386ee0f4c04a81a90566099c14f854d0d9a148a159c7e72c29098600b85890dbe2c02025c04500960b3403ac0790161012e0a680450c2a01d416692e921c60984880807327ea192c0258099286a182498e92bf291e12242e382b2809701cc30a809f009601340f080e70add0fce3ee86b8859b01d42c4814d0916099a03ac01700ea07261668b0080eb0534ab88588808b005c30a838300ea06fc0e487e11cfe42dc1cd82fb008907de3128c1e808b005c1eb81bf039a21fc3068e6f0402495c58088112c7215f46108c331856015c65685010089072630a8017039201d40e6810f0bce4e7c14b41c987460e6c03a81bf039a21fc3068199021e179c0db850f2b3e135c26d843f0bea14c40fb87f92c7101d61eb81cd10fe049c30681c9127205f42f383f307ae18340e4817d02ee01d424f8563257d179e43f83830bce0b3497f8b010c96012c2b745e784ca099c02586d50add096612c824b23f916fe41595b50be616fa2e6c37d1be611822e1c25b229116fe01085228b771a2419140b181624ebc14b45b98ba2248a2d9c52f259d16a611081a6819b535c0bb80eb093e03322bdc57b29864e8a178c1c505e1165e66f8a151a7915e62bc93d0896312c41ad835905f6086c068452f81c614ba2bcc9cf04c914be06a80e507e5106eb21854b0af106a649c81e10a5e06a40bc841a85e301d414c426984d20bc497f44cd8e16165a17fc199030618243a08771099a0914507962904d60bfc212868e8b2f) (q (ReplayFast.packedGroup 6 0x1e9401940878c1207cc61c84450a1a021a11fc23f05d24862051c0190492174400b96d90146046c0908625073104866bf858d1b29046e30a96e88147006430a84ff002e0064124887f03a21694b6c81d7014634f4304898111b625fc9498cf51b2a33642fe83cd1692176c0dd8d271aa2058c5ff958908de16c422287dd0b05028e0eb887f03a216944c088db12fe5b642e8811b0c4a33546c88cf11692176c0f980a31a9a11145ff846e823734e430481d10b4a26144a98981125225fc4f196d90ba234bc1288d330e6210343b287670242129c23284912b2103de6e08b491cc10066275859d087e1824b14801710fe5b64124882b023613b40028c3501ee065c00c411b802e09240e681d1000a30d407bc5fb0ba218744c088db01ee189404540f78ba218744c088db053900665f785f32b6a314458c80f7072e0e7c2e58019023616da153cdd9169236c20f9c9e325261824add94e1142a17040f9429d987a2d24638426b8ba217ec30e898111b609ac3128dd3006e36aa135cdd7169236ba134c1d107f9098662080c118e90946aa89599079e337a124c127002d09162cc8470846f21a429a405b8332016a11ac60f087908be2c3842a84570f4c9c54227905e105a0a3c87d028d03fe43480fe843b0014616420b90d212aa102c87108fd07de13b88c881530f6c05441c987760d7a0e0c86905e506e61d6833a83630f0c22840fd877603f20afc3bf044d051e2cf834681ef031c18440479b1635d46c08d45199a17ec2c682d1028a011a074c5d3075e030a037c5d5075a030a027d58f1a2d009602283811035005e0278549004a005c074806f0a7e03da096c6fd2c5503de69d8d3d19be0f142fd96ab18ae18744bf898113164a4c94b88a90376018c008406f81d2005c01280f7025a0f0c2fe8d311a7a174430e8c572d5637a44bf8985131603cc39887c52526254c45481bb02c601bc69483a90aea57cc695836106d2512c67c821d018e34e43b38495291e39bc69984311a5e0e64b03406f8be62ffc83496dd1a720b840378d10825b013ca6940f7802e013c66f40e9802e34b205cd2a10f0a1e2463680bd01721bdc38184d880df147c29140538826104426c4017804a013c02980170baa17442e785c5005f33340178d80802f152400b85fd00de18744bf80e9062236a2074c0170bfa1874169897f01d203dc1888d2681ef18545ed81e281d301e42fe861d062225fa00bc01719e903363128d868147348c3128d26802f189467882d3002e3372029c0251ace35cc2e886251ade13cc6124025804a03a402980cd078617f429f861d12fe4a4c0dd8163131622a44c092971a6234ec1d7883d091a3bbc3ca83611a721f64185887108fe4d241a5881b01461cfc3678bff0065033602980e9004a152406685c500de3622066c053004a03a42e8854902be01be1e185fd0c3a25fc94981bb131622a44c0929718ae03dc0c98827075e20f424682a512561e1c182812c802f13cc00b405380a60334698405381d217f42e8861d131622a44c088db004a013c30a80cd00de21ac0299349011634ac2ba90691a5101be06680251a720b840378d10821704ac00340cd809e1854066802505a601bc16d8d2281d3013c66f8025009e56ac03040cd8e96108c435860b01d20d2a030c2db19e1009669680cd009e00940028c450bfa018464d4025819a594c027802520da33941e685fd0c3a25fc4c09293252e06ec0b18313061615646b88d6f09823502012c0cd2ca6042c1e685fd004a187407b80f512fe4a4c0dd8d67036213cc0a341b18bfa04d20a3d6530506058c2fe861d1302258c4948a671ae2354c6b7838902ca1bf42608cc91a8203647998d690fb239bc6b296c7081a12a425385ab0a4a00fc0a388cd0029042e0278ce4819b34b4305804f0c2a03343a5886b08464f0c074c0e904a2078a066c06f012f04446b7406f90d20b1a029c47503c5013e029804f183d014e02780052a1a025a027c09700de013c0298d3b075e34c469e85fb065e13cc69c405389e6060c08181cb1a7613cc24383e51272014c0668cc31a6234ac69c83bf0dfa242c1b08367021633e2027c04f012e06a627980b385b6069a027c04f00de02cc04b8103127206a416d84f3075e209c1e08615111a369c6af85fb2d5637a430e82a7055e25fc4c58f891152235c19683ee835336a431284f31b49013e04b81a902060f9402980cd1272072c037804f2b5608dc16d8d5f036206e41248d4c837316645ff95cb084a0caa0d8c6150362169427696e883630e3c4c041ad89da35ea0d4c09700de05320afd5ab026d0536279813785b6369204bcd2d012e309209acd671ae2142468b4097812e01bcb2981351ae5025e03795ab046e040c243817d0e62072c1f289391ace35c46648d6f0776178c37e8eef1a2e277416c8053114a33fc066876b012e1aec134406f80de0ce409b8c1f0206072c49c814d1a79056e17b80d702b505362fd8cc31a6234ac2ea83ad0c3a26044c588db1152022c92f95210aea02dc1b08d290f6615b2041c43b1afd01be03780052a1a04da037c339026e072c0378cd9199a17443128cd5029a057a037c5d500de020c31284f3034f0b4c691406f875a17540c8810312720f0430a814d00de01e441485fb0c4a5aaca85861d054e13b44bf88d708865ba419680c28307) (ReplayFast.packedGroup 6 0x33941d785fb017e0cbc67840bf99ca15243b08283075e17ec51d85d1054237a4b55861d0d3626044c59297115220f441f87850de61c0c37b84dd17ce24344e28cbd05ce057c3e74083824e004460c801119ea005c04180f10022337400885fb006e02fa078ccf50bf617440eb8cbd2db210246758ce10802187205fc1d71979020e00b801119ea17ec67985d10c3a14244c08cdd03ae26dc65e4011810618540f381270021020e0088083024e005c05f835501e104d61358cc081e317442fe861d13024a5c09a821f05c204b469240bf817e0042063c5091a1902feabf80168107005c2ab80118c2a031c0f380c7010617f42e88017002235cc6d38b4b1302236c1708d2704ee02fc2a38cd8817f216c92f40118106145c4bf89e3142a1f149498dbb01e653844c28953018e17f400b82a10022092417e830901e21c041708a671aa6059424a84ed1ad2359405f84a881e3278cacc81f3092a13b42188d1d1a3210342c680f08613592418482e106170b7c67f43099a2e0bfe1718cf685fb262c454898111b625fc1748d1719820eb4013807b05ef0d84b1b8d1485d32d24135c2e1199109264bf92931b7603cc6918d6f07560b7403d8d0b08a6357a114c2e100f6357a0c0cd2316923352008c51712fe278c50a87c52b321cc49498dbb01e6031c00b92f1072600440c089e3142a1f14acc8731252636ec07994e102c6147c2918e7083031434afd40118a2e25fc9498dbb002e278cacc9019142a5384031854905a200420bccda52c5635ba063c083018e30d404180c70bfa174430a861d05d225fa063c5fd018e2d2c4c088db030217f40638b4b1302236c00b84090ac235440eb96d919b2176c6ca40c78a2e25fc4f1801707aa58041cd92930662260494b80c70492577c13540c787aa580413b85fd043e075c17b82288107020cb2e40b98c2a088c0f1401192fe4a4ca708981252e236c34d85d1002233245338d711aa6059405c4011931622a44c0929712fe00446b08cd7010f0eb403d40838bfa174400b861507aa13cc1a188872bc2576417e841903c253b42f995b5018e0a3425a87130d8e1f740bc861d014a25fc043844501050bf600285fd05fa00142fe85d1002e0bfc30e850912fe353c6b083b126f10bfe6928d131a2a118c1da937912fd0bf66d485091a4d0bde2e8861d0a122604b3a8cd685e70df4a7642f18e925242176cbef03c10ba605884fe8093036495d80e70de604fc0244223818e1d24111842685a309dc2a342cd86f6085404d9570817f02fc00342c781b214cc07342c181b215ca15bc0f306dd0ac61ba9512855b0dd4158423f87b608fa14ed66311cd09aea2781f284d307e48c94261820a0dba124c379203d091630584f880030dc4000423f84ee56b20a8c151005506066938b4903ae33620bcc441061e15fa0a0c1411b8d00666e384191b89005e00c80171851033620789a6802f006469880cd002e00640938d8a819b03342e78019002e1714b6c8d80819b13cc00c80cc82835b646e2407783ae333200cc017003201dc08d8c330bc614242fe8c190243073460b411b800a3072058c43f03e501de276801700ee048400b801900ee046c69d81d70ba217f430e8981252e02c4661411b823604860e88cde8237049c69e85d10bfa18744c0897f25260f44a8594e10f8a058c08d858507320c5c69d81c90241046e44385fd0c3a25fcaf092931b76538403183d1118e1cc4a8587c513024a5c3b0812707d234ec234811b0b32159c1bf89090726280c090c1d71985046e8478129047d01de00b81270032174403b84f3023609a40a0411b8ba217f41e6861d12fe260494992970376058c08d8121048a369c66c84811b51046e2fe861d12fe16143128437023501de00b80190b4a2604279807702f2075c94b812703a209820bcc01702f20dfc03b84f30b4a00640eb85d10c4a26040e88ddf04d601746d7417980ee13cc00b8019024e07442a2407789e601dc00b8127003205e41bf81d70b4a260414e85d10c4a16944c0929719aa087c02e8da482f3075c2fe85610ba20f3405a968103261894b6682ad066e357a0a0c1d119e901de00b801903a200342d2898111b6049c0a085450fc20de41e9953f02f2060417a81d1024e075c124900500ee15ba0a0c01707a61f841bc85d12d02058c1ac82ed08660f3405a85a50bfa064c00c800d1302236c09381d7055a0adc0a083ea856f0d641cd85a513024a5cac795751cfa130472d42b380ee0a5a156c5a512fe20a43129551056a235c6d283bb0b1d0aa6679958f19b90a9e83c802a853b36a466c92972b1e017469342619b62378c2408de0849309ac15341578f82055c192422999821204692421f9a46563c6d242098dfa1c0469240f79102028e3d9890906fe5aca00cc01701ee0064b6c8cad09e6028a07bc0170146006427980f7018e1d1c10486c7088a0fcc76e82288413031c3ee86c7160e087c24240f7853a005c12480a309e600142d2898111b6220407682a904c2458c2cd83d72bb2001413086152bc24f9c07b822925ce08248ad42a9802e028c279829d0ba253341eb95d911020f3caa886152bc24f9c484822908be0ab490c844b23350a7600b8249014613cc00285a51302236c2e8808b039a031c66f8d3d0fba16944bf89e307a259c405a959902c603cc398851e84a3))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc967415f8092057c0e98da082bf057c024817903a6334a0bcc1790dfa1b4405b85e305b6074c69092cf1a6d05e60e98d6c82bf01240e98d9e8093057c02481788567366c0ffcda9252235820bcccf119ca32f467986fd0bc61b4466e82db016e4b3c66f40498092357c6b18cc71aa6358437e84810bc61b4457a8d15016e4b3c6954049809236946d48d7119ae00a416d80b7018234ec9678d2482cb0b8c686404982ca35cc66c8da700921bf469386d105b602dc9678d3c82cb180c0bc86fd025a299c664848107761b444ea8d97017a4a4ca708dbb02ca001a0bcc5dd1ade33541d785e30052400469180b711c205e2096c5dd075e4004096415f9b0a361c6c48d671b1633346ab8ce90bc2057c1dd83c52522346c16d90011b0634c4b1590710de61e540ff8d45257622b405b8d0306ce3d2a0ffd5fd06c607fc6c042338ba658aa00bc871002d04261ba82f503320424a68827b200a1ea411942ab8bf6570a14cc27d005509e61ba84a484d70f5c11a401785ea0f7c3ed8fd91ec60dd425f873f0e8a12cc2d180168497075c616424986ea52920b9c8eb13d605ca121c2ab01cd0896b308f3284370f9409c84868213066408494d0836b06d40f04207820a0854ad841c3849647ea0e0c82d10d21ecc45996410e1e07020dbc82d07c63f3c13b95590565024e06c8373052e42a413c82530126086c132401985ea00620d0c87b12c100961c08024824b09dc0ce410f9df604261ba8f8281fb0dec10a8fd481032c8c2f681c3037e043c08481b70102550a05fc7b3095902a66af865918f10146219805100fa4ee418e402f842a14e4b2440258ada0684192401986ea132a00bc82106b20d5c36d86c71f6500460088c2909e600446c380191ace011c00b957f002230a40088d8b0152009405f85d50b9e00ba05fc0110032359c00b80bf07560eb468d82d1199902fe00b80111b0e00646b380bf1aae03f46748083008d03f600880191ace17ec09240bf802e004400c8d67020a02a43f0851506de1014681404785c2346a012c0111b1602a401285d50b9e33342058d80804b005c0088d8b015217ec00c8d6720ba346c1d580250396088c67481251aad009600b80111b1602fc08080a9083221ec82e8d1b01fa355c00c8d6714ca37a439887c505ba13f401882c91a06011c13f82190db6009207ec017166202fa054c011185200440548d570032359c6c483af0b8a17ec07e8d8707ce299207ec0110032359c2e28d890152355c1d785fb01fa33340e58ce9024b01ec30e40fd8022081c6c081251a36005c0548d570032359c6c483af078a17ec414819101fa03e41a6815f004e5a5442c8ce9065a1cc49688030840f00440928d1b0032359c2e28d890152355c1d783c51052081c66681cb27fe33a46a28193200215d4177962b125e0a1c46b4207802200646b38d890b32141c0928d1b002e02a46ab83c50bf60d344f1969510b21f14398815f19d21834b1c845902c6081c112824308f635120afc34d075e40041c3828718d9049600880191ace17146c480a91aae0ebc2fd801704d636040928ccd03962f9c28d8ce8824b005c13b80110032359c07e95fd02be35146818bff2d960a6410c81248153004461480110032359c00b87e10152361c17185151a0502a600880191ace36243f080170492346c1358d81015233341228d4507da163416e82ad9aea0b3468140a9802200646b380172bfa351416e80a91a0509ae00e80168493005c0088d8905a233341248d812bfa35140ae83a50559092600b827707b6004400c8d670a0e1664ae78ce92c02584c8698d03125e0884013834906d205746a2424587b6065c1ba818585ea046ea0980f184220c7a05fd4d30033006400886151b0e049c6c585fb017e03c40028d1b035e362443f96d9039a3144ada8d8119d21ebc3d28b19072e173c1e88729016a1ba4b1940f183ae02fe0088c290022005c0e88ce90282333400c8d87024e362c2fd83d51246187468d897f035e0edc9bc8d891dba355a04cc87f2b110066008801903ae30a200cc887002e0d0c12280110032362c6668d45105217ec0c883b30c3a260446d92970a32176cb6880b71b0210646c48c6d2542578437983071aae4aec1e593fd1a35020e1f08101279a05f40bb8098802302fc00880170c2a03c41b2808281e3004405f80f1023630d42fd8037182e07340a98c24823702fc08d40f1802e0044b1680bf0236174461a85fb0c3a14244c0898b11b622a45a48c17039a03c4612415385c230c2078c3ab196a30cc611836320d2308205fc011002e0f8408093cd02fa05dc0e581d1127213cc04c95a90ba202fc07881530c3a17ec1708da682a7260446d82e9030103c66608d151a4e06441d683bf14ca20a42fd8de90e6218741658981131609c44548899065a009a05fcd731992345c2fd8036813309dc15940838c1a26840c2946f0eba044c95f817702fa15dc2b5857109fe127424f802b02a6020c11295b08107107c04c86d7091d01262f182e11dbd00460088c19009256a400b40498022005c04180f119e202fc6728cf50bf6174430a861d130224a44b184ed05c2339c66e844319d61634206804903c503c605f8cf50bf633942e8861d1302262c46d88a920ba33741d58b49196a32f48348223277902fe67a85fb19e602fc2848cdc817f) (q (ReplayFast.packedGroup 6 0x4dc1d78049199a33445fb8cd4809301240d4c2db02470b5c6854049870209940918381009102ce84380b2829b05d4a59402582060534279807909e606a40e5804b05b617542ec80190f6600446af8d9913b20b5c4f38d0b11b600920a6c103029a098c0e58cd884c705341318103075a09ec0088d8b1b5236742fc832f1b4e0b5c68783810db60124091826e829b040c0a681cb05b613cc66a414d82060b6c0a6827b09e600442fd8d871b3203244f189d91abe092413c87b9130239d46c8427b89ce040a131c1a9020509462728010847b1f244ec896b0ab908de3e4950a846b01744c0410b93b2278c064410382060fa4085420d87ca07020fec7b902aa2bfa0fbc58d09c234620f8c7b928e1040e0818c311866307c61088552a1907be30a906903d1077e2f795888207040c61081df13024a5cb3287950491077e2248c2d045e30ac3dc8248820730c46119087183e077c1b38c352a1a174c10e89d913ce27b494b88a90206306a0efc3af0ba6548449a895b2d4630d20eec33f203d04ce099938682b70a5c1c08aff02b60c7a08cc86910560f9430988b9046e1c3c13d964302320a6a0edc9e711ce0cca0ecc4e7001d075638e826280cf0be40334015924200520e9c843063d009e0c9802680a7014c2924027875a0f14414802712622d1c30183ad0bbe0f140138f4b03620db449780bd02564a4c00381bc839f21a40e7416190d2058200dc8690035073e1f1820d0b5e56844318753046d069e4728ef682c359043b682350a560e4c0d3816104a221220d3c5b10e1e148c42282370f2505ce0f781f111ad05c665e816b198d05961dd83b91981051e1da83bb198904d639b88e8822304440d38d6e82230b6c088412f9a561f2469a412d87760d12081c3af107e20f4a9086f30f2a22b415140e79a1a0d9c6b04049852e15b463790a8801f0124277800e81470eacb5a4083856a0e1a024c00f09e630ba007c049001e020c43f80a31a9502b677b873702e5020e0078c2f001e367c02480ad01ce06646b6810305c60b6c6848d3703ee0f8413b89a10106049609c823c81cf35b40f182db05a234da056c00f1ada367c1708d20801f012400781dd18525b640ed812f03ba220c3ca93fb0de6305c61080571856177c27496d1184e237c46e840d12aa259425385ab0a51003e024800f01ce35bc09280ad034e34e2092c0e71a4635bc6c38da7024a33540c088d9025a4a4c61883c51052074c67894e11b76058c07982dd1a1604d41ee8d5e826b04bc6a68ef706c60bbc6cc830d028e3642096c2d31a71039e09684f10041037e2ef925e80430b8460e400f89e230c43198049004213a40ec810b2b6e0a342f282eb02be09dc0ec862f26e2039c06f8c27026a0294007415f8eb61adc26782c8826b1d6c365821908ba07f2047d6b907f2115a010c04909e2042c0ef85e525ca1bcc047884b0d1220ac13b83e10042149a085cc1f05b63092024c04902be36146d0810b1a42178c9608cd28217057c617810b03ae0122085c04902be36846c28d9f19a630bc09a8da30216363a09ac13510ea012209ac15f185e36146d08049026a34842f181d719a504d60af8c2f0092075c09a410baa92042a09ac15f1b42334c6cf8d850902277c4539377027e1bf436880b7009204d46a5415f8092057c0ee8c2882bf01240b2872b02be18cc0b841799a4e178c66c417182e2348c2f181db19a905c637e81db03ba03b48b38c17018230720b2c1dd1852077461881dd02f205940af81dd03b605c40858c1682e3305c2408c3513aa4a4c0b8812718463bdc616419d85b2306a0b2c1dd02ca05e60ea8c1882cb057c0b2954903ba076c60b416583ba059443c8c3482cb4bac61a410b8c061bf41dd84810da2365c4ea89df017a294494988a729c236ec085937682bf07746194049809236842788c32826b0a5c14f856f073616ea024c1350092367c6c282db1a6e1bf41708c2f1a4209dc1688297189e334a024c049026a13c46148c3105b6057c0bc8165183d05e61d78eef13be229c60c8c1d1692073c60b416582be3dcc60c415f875e3bbc16d8c1f02be05c4611415f93aa4a4c77b8c2d10e656ba09acd6d025b13c46124049809204b46d181d9186904b6024812d1b420764619412d82ca30940b2815f009230a409a8c23185e04b40e78c1882cb01240b281d91ad905960af804902ca07646c2416583960f1417083af1dde275416d89e111520fbc1b0816503b233bc0968d5c82cb05940bc963703b233ba0b2c1d91a6d057e0248d9f024b07646184049809204946b98d8b19b2369c6d485e31a4e30d416d8d3d04ee0b8c0ce8d0e824b01240af81251ae2368461982e11a4a05940e98cf282cb0b6c69d961302c904960928c25026b0b8460e82db05c6307c60d961303ee044c60c4125824a35b46b38cc90902178c4ea8d17026a074c672413593c64064acd8d2c824b04946c282e11a3604d40e98ce8826b0b6c698961305c6340a092c3af078a1bf477782e113aa277c4f082db05c6229c45483ef06c205e40928cbd026a330cb098cbe824b177436881a3017a04920bcc17903a65944690417983a634da092d29302f258dc66e812519b505e666f8a5129c2042c6dd415f9b3e13c461840498092057c6c281d31851057e0af8c311866309437e82e1182e307416d86d1183e) (ReplayFast.packedGroup 6 0x32f20d5c0c119d506a61e685f90c3659c44bf816b13c6357c8648d62830718540da41239dee308a084c88706fe505c1c983f6813720b4307946c812705ac33c405d804a597402e406f9aa64a446b9405d807a17e400b802500ba060c0d583c101260b6c66a8da500de30c42c58d7b02460e0404d854e812706ac1e08615044a018416d81091b22161c6189671035205ac0498d5e835717e46728d6f14ce35c461281ab199202f41dd858b065e359427b8d66835733946b885d3079a152430a8225080659c4026816302d635cc1898d528307017401e8017004a18540c181e2833f339477b8d528307185411285f3030636442e7822f0b0e140c4c08c3112c60e3415c8d87027e149420681ac8307185411282db0be6152430a84031ad2173c117850313020e3461289631ace0ae409f84ed0a4a10346b241379b220b8468e41359ade345c0d78d70815b336466a80ad198d04be6ab92911b15025e2e78587012d03066ac92911b2902a65a58d80812f59c40b58d5f1aa60b8468a405d8222005a01ec03d004a005c04b80a901823f7407b821d03ae33b41bf8d9b19a2367402e81da8183025c01e80a901ee030409780f59b0603d468f412f89f630b2060c03d0182334207ac5e31b35030604b803d049502a600b8097007a02a40608d990a42014c6ce40c1843a139c6c140a9802e00f4038cd1f05aa366201dc4a10076236c94b8263169231b4639403d81820b5c01e405f8556068a01ec097002e00941288615122200440a4803d033e004201ec6151222004407a8149007a049c30a81e101ea00442f88911000a0f342fe95dd0c3659c44bf816309c2278c001805f00e2307461a827307720e1c05440f581320042060c097002e00941288c19024e004404c8cf303ae0dfc67a8cf10cb2279c94b89a719ba017465e409781ea025c2798c2c80df01bc1b080c081eb03d400840cb8776032a07ac0f509ce30b207ac0f5002104262e985cf1db103d601280df89ce172206dc6ff077204d205ec5d5079a17f4b3895dd0c36018c07a8981252e257c1c44097802e025c16b80491ad500561d685d5078617f45a5897f1302262c62b929311b622a4171861f1dee037c1f7806302ce0dac05580bd0029034621b88d8818b09e400940c1846a0a52057c3c3075e17f40c985d3104e161c11780e92ce225fc4c082dd02d6059c94b836b2cca08cc48f8797050e031201ac5fd0ba6010430d897f13020e1c46d828b0f1100a60608028802f34a400b8025006a337c7ee8d3d110e02bc69a9291170e34aa057cfdd1a7a004407b8d3b09f617f45288761000a12dc688403599be00d40088d311a6a17f41bf8b4b12fe4a4c77b8d2b07a60bd480f80531a7900d604c8cdf06fe014c69e84e71a76174c2fe8137000a340430e812f006a25fa029c3d9050100d61e980ae802f009430a81e3004a337c696805320d234ec06880171a7a13940c140179a5a41a469d80d119be185400b8d2b006a4ffc799832703ce34d469880d91dee0a74688403590e2161408483990fb2081401a86d90e7e011440c40d18ba61d8466f85fd0786294430a829501d256fc4bf89812526278c94b82332cca1e5433a80d11a7a165caa887850d361b8c26e845a81a30d8443880171a563bdc1b38d3519f21f642824053804a337c02980d11a7a036c0c1c0111a6a04249488b131a55036e01280530c2a0c9c04b84f70731034602985851a72337c2fe8d2d07861854a1e8d3b0306174c1d788ab065e187c0de8d3102c603cc7e583270fd604241cc814b0fb2409c06840539a72337c2fe81931a5a294406d943d1a7a20a411580111a6234d42e88b4b252206ac26895bf15aa2604695806302ce1cd439985530f8e258c05f8b1329ca04fc699849300a508ae66f80db1a5a17640c140db9a7217f469683c31a76060c2e983af052a03a4197898106c2307c698929701b6120c14b401790e24d2400b41379a7234440d78d3a80e303cc1e982f5045610cc59682490fce50b4a1493b70dde01c204bc5c9004b009404b813703a234b209bc097183d02662f78098812f04dc0e88097004a350209bc097184104864c0822e812f04840128097026d0a8e12f831c841b0b546b7409783a2072c66490871ade025c1068d7107760b5c6b585f9065e0a8a16bc4e70021025e0e89087012d0a8e2738d66853f09ec618429b865e346a146c78918da02dc1c54137824204dc1f2828186fe21d41fb427b85aa30720c0c1811b0d04de0128c248243009409b812103a2072c6644121826e00940908c2484cb161c6674263987a30fc4d38c368493171c1404137826e00940e081d109e617ec6b7865913d6256c2738b4b1acd082e4ec8d52838307446b94137804a30d40e08137184907062ea86251861067e2708cac826f0f5c25e408b8b0e3652012c025011634a2081c2db1a99022e012810305b613cc6a64025804a040c13d808b0396330a045c011075a34c469a85f9011634f41f290871a7200dc1978d11038234ea045cd350bf20eb42ea83c5011634e4197950b1a760064097408b9a6a17540cf8137021225e456a8981025e236c045885504f234ea09bc7b90bf203244f1824913b234aa084cd330b0e34d2059cb491a3d012616d8d98804b040c0128049041a01241f4820b0221012684380b309ce004408481cb139e))) (q (ReplayFast.packedGroup 6 0x1874165897f1302262c13b827f13c64a5c454821102be019cb3283ab1b52039c65a4043860200f40898023002201741bf837506c20c0401e861513420424a3f827700860114201405d860200f4089802300220c0401e805d03322684032807302ba0bd411c94a91d2a03b2039c9a107c201b6056831e80cb26841f087b70f52083c16495c500fa0a9a02ec02300220c0401e83e1033226841f8815d05ea0c7c029c7b300ca40ec108402389ca0c0401e802325d60c0401e861507c2008c029806d09ce0172036c2f507c206642699413042101761ba817680a70c0401e810d00a6072c616805d07020dfc01181df020e04dc0758073102e027c03681c280e7008c0ef805d06fe0e0408681cb060200f40298c2d020e04dc0758fcb00e64f3c09c410784ee58ba039c05d021a041c180803d01a6014c0e58c2d1f960e041bf8023026e01cc14440eb8bf2063c075861a80e7169407581392a7601cc12040eb92fe278c0754107860200f402981cb185a0e041bf802303be0f84407831b0fd604dc0328106827309649ba410d8c2a01741bf8138820f49cc93c91fb051e1da41268df4812b18542019689026e334421481b880bb008c180803d0c2a0174179809504ee027479e8296812b017401181df060200f430a817d00a617c47e58107012a1b7c36586d50b46511c40e87ef05f21444b258320812b0174180803d02fa3f2c08383290316034c00482170046014c30a88230b4602541364107860200f402e817d00a617c41f081990f6e1ea408386df0d96000c01981950932184412b41078f521edc01181df060200f402e82f302fa014c0e58c2d026e3f2c2f883e103320634083810d038e06fc0c5825304be04f412e829328260e9c2e0819504de52ac15f82bb2a36113c10588210476084a09bc6150806161c09b4213a4e649e4933927b066a4862105c7f508ee1ae20c6c7a9060200f40298023031a20843f7904329210636180803d00a618542d1848904dd05f6180803d004601741798615027101760be8fcb03960c0401e8053004601747c1947e80bb0c0401e821307c206cc3db87a904161fcc40589a1054251d4056827f031a3a542d686ad1e9a0172109c107021a094c151420b860200f44d090790426306a0bec4e7060200f41f080230c2a05de1fb81e88047139c011411b87e24d2c1914023860200f4011837505ea06641f0811a82eb4be435c415f9a2a27646934067841635ca011c301007a52fc0114045804208c2011c301007a0f8430a80450046057c0e685f11f9622343d996dd0bb21c740ba8177060200f40338361008505de2c3858b1aed010e6128c35183a30ac61183ab0085008e0228301007a18540af81cd1f9622343d9802302eb041c0868288804718540e6888d0be25b7438e87b31f961524180803d07c2034c011415f808a0c0401e861503d20dfc04c81330b4a26040af81130a920f8405689a082bf305c5018c328267161c6154023826620541c088130512008c85289a1280a3dea099c7b300cf074c7c18066808b0c0401e811309c201143fc87fb0fe20c0401e8c2d00a618540f4809906fe08741f093cd02fa05dc09990d516010116180803d02261854180803d185a014c0f4809906fe2ffc10e83e1279a05f40bb82350266011440f86cb0daa086a022c09906fe20140328267043240ec0224133a88608540ba839b04fe0194a7d804502be04cc18e415fab72057c2ca4235985a0c0401e83e1279a05f430a805303d20dfc403881102ea43546168301007a185402981e906fe09ba10dc0330dda40ea0bacf83288503de07b817483b70bd4a5681da8387070c8a342158532510a109c3f12992062403e910e810b0f84056934b010908161cd967d0319076e129831c835b32fc6818b4919ed05ee1db85d5034505d61b989e4808f011c6b341418e56458c93c96f70522050207bc215119205ec1b9817504fa03dc01541418412346a09cc4e703d1048e4ec8c22821351bc98095b081f30e6c17a821a81ef53c485440eb98aa2764631408587c20664a098085064103761f894f3015b0e6c09c409d81ba4b3a032c6ed295501768bf916324fe486415e80ab00ca1a8c9eb821280a70f8404e8fcb0316034c075403d80ba00f42fc802506fe014c056888701ee03e45c381d7121206d41c98109045e186c0d585850b161ee441186d90456339a084c97f13024a4c0d68ef703fe280c66340f98c2a0784084800d035608bc4bf929313c6048c67189d919e902b60128017007a0174029837f0bf2076c0a080ad07a60bd40eb81b501f2144c10283cd037706ec18c40f9836a152407c82350492369c0628cd484930924009804d04f20992124ca9d19b2022c05e42359b4a36a4b44804c81f317e46788cf319ea32f467580f9219106a62fc8d8b0116169c69340ad8bf2075c0da820503fe06a4056858b077608ac27b812f01920cbc94982339dee357a115cd7f25223552102c1b519e2189467a414181322fbc43f96d9028257840d5822f0b0e25fc0d489e319e2432467a41db80a60dfc2fc861505da081411583d305ea076c4bf822f18562c4c0da861c845708142fc812303fe4a4c2e99306840b33c4679805919e906ee4bf89812526407c46d81bb1e262a7466c8da902d2059c16141dba03e30d20dac5d30baa335a0d6ccf31406) (q (ReplayFast.packedGroup 6 0x8c0048301007a017c0058cf11a4633546d28da7077203146af9291006a36642c2803303e204fc06893768067185427096e880170c0401e800900be008c0058ddd0066004c05f8d26802700ec0b280131a3e330494880c51a29004e180803d07aa269c37f89d5252e010494989e30026538450a855126f2356a01dc301007a002402f837f0046366c66b8d2503fe0bd4009803b11b605ec028813f0bad00ce6ee8cf3035e3372005c023060200f4004805f036a002c2fe80971a4e33046928a4907a20eec01982ab027e13840d281f11a3200fc68e80cb0b1a050c05a846b118e5b8ca7080ab0df61b8c39a879700c6136204bc009012e002a05fc1af1b51025e2fe81af09ce30ca005ccf319ba002c67a405f87aa0a02019c5d30776017a011c301007a002401980230022025ca1e8019019e36646af80bf19e1033e0088ddd0132004403780b3169625fc4f182e102be347a059c011025e360a04cc07d19c9025e180803d0012534c019c37f2725008e3d980090c2a2e0c04c8023086a1c3400c80b3064e033c019809701ae357c9488d98812f01bc1e18d9d012e365206bc0d71a3e4a4468a40d785c201ba019c615001205b40a58fcb060200f45ff8033092e07ac2228609041e137a067c00909ce306205fd2911b4d01be0378d6a8167026400494d2813f355c68a958f1ac102561548ce8812300446768d831b32347c0488d9a810b0b84685407d85c23372039c3c30792354a021c0431b3101b60088d8301663342032cce9197a2d2466e405187b60dc41fb403b85ea0142011c64b0c9a0752004c009060200f4011819904ee057401d8101259e035c067806504ee0f8416287b900da0c7c10b825e80db06640ae951c80cb0e04a3f403b881206640ae82770c2a07a40fe947e801301941c08375004600240d080bf0b8a0c0401e834312e600ec0e580530bf20212032c023001202fc180803d06861ee403281012d3a3cccb334065860200f44d0806505ea0c0401e94ad0012008c0a687b907c201b4015827d209501b60ab8f83058a0b2c1a980d880cb0c0401e89a1060200f4004806d05e21b6c01180bf034201940e580530bf21714008897307c202b404f82c5059601f439887430312053c7f880332aaa1f1404a406d817e002401181a100ca072c02985f90b8a0c0401e834312e60212032c02300120c0401e83430c2a0194180803d13420c0401e80090686008c05f80110f7201b201dc011185a17e42e28c1d007601ca06cc7ad022d02fe2728008813f1ee410283212aaa07b404f406d87c21854036409f936209b2036c0ad276207a2032cb1303d101162ea85d11999002604f8301007a00240088101008a03e424392eb28de56c44d885d6808b027c00481d1039603642fc806506ea0e0402285c50109011604f8011060200f44d0806506ea008c00481cb070251fc13f81d101b217e43dc896129ba2054409872920ea1a2c0a781ed280a13b40228d750ba20212032c301007a26840118009013e00440e881010f720f8430a806500da1ee41f080bf111a20747c19301058902fe41580be80cb0c0401e89a1013e0024011801102021ee41f0806500db03dc0364065804616840018585060200f44d0809f001207440e580d90bf200440808615017e22342e2872b0c36260446d9297030206b40328209246a0954094914c817f1ee41f0896129ba074c08780ac813f139c004408faa322602022d6b9011e0fe419e8e40807718744bf89e3013e057a004c0bf01ba00442e28c2d0bf218744c08009007630a2004c0dd017e004461685f9039a04d40048381008900260118f3329d2004461685f90b8a1ee4180803d07c2505cb4e9445001203e4ae28ac900b903760cc802302920c0401e89a102261ee41f0861501ba055458980ad064503760cc81491342044c3dc83e103d20dfca52806c817f008c180803d0c2a5b644d086111f4e07a4070811d017e090a06cc0111b3235ac021c2e11a3d008e02184f30045031e6e280110c3608bcb448d81199e178c68e40958c3a25fc4f1885300bb017469340858c3a25fc4c089e311b6057c04f81ac80a70044018c0f519a1008e180803d00860f840cc802304ee05740168f51259e0364a3f820f0f6e056a011c301007a010c080802300220f840cc861500a600c416286b103962684308875500fa02541c080f707e206249a5808502763fc42fa820f105e159204ac9a107c20b14a3f957705ea03c2032cd1b1b12257c6664053860200f40218101004600440e589a100a60e0407b83f1269642a2029c043060200f44d081cb0736008c0088053063e0dd408d4053860200f40218101134204240e881cb04fa008c00883e10c2a1e543d98053111a03741f88361101e03bc04a814080bb362c2848da880870c0401e804300ba03f41c0802300221d3c4d08f6120f2062202ec04307020172021c023060200f4021834312e618540328375018e119c0f440c780220c0401e8343185a306c06385c5013e3072063c301007a0d0c0f74065860200f40898064813f17e430e897f13c60b74033406580460044180803d008630b4032904b00460044180803d068630b42fc89730c2a09dc13e81e920c6076c2e2861d12fe278c0af806705ba01ce0638d0280cb17e4180803d068625cc1f087950f6e1ecc3d485c5022e) (ReplayFast.packedGroup 6 0x2ea05bc0d301b2011405b40d381a634f205bc5f9078a20a41d481910c3a26044c588db115206940d18cb5016e0c0c4958271052d03666668cc319b2148466a40d79b160f1c6c4407180e234d2069c0791ae5034613b836f0249033e01e802519c1032e1d68191019601a446c89d50c021882065c303060a3f0a063c3b3130257b44c54069879e20a403440c58ba6209c1e185fd03260ea462b861d054a26044c58899252e22a483883052be5018e41480630326154c0b387c71226124c07d88c104ea137426a8899082a07ec182868081870ebc2e985fd07fe160204dc5f9013502fe0088d6a817700446c140198bd20062048c3c3012102c6b57800e815f06640f240ab8b8a003a01ec301007902a69b880a6813f18744c088db252e0a34096406f934e027c03740a190ea0282047c3b3011d028e05889d4811f173c0a2808e813f013c4ea408f8bfa023c30d409d8bfa1744333409b8b16169a04cc3d12bba15449be40958bf6025204bc9c3045d02561e280c281230f441e68e8c8077279c47389810076186a046c2ef07223bda043c70513aa013c020407398ae0abcb55406f8bfa175430d804d000f25fc94994e11302236c2ea83b702f65af405d812b2526064c41483d102e6001a02fc8d9009f4a4c4f1803b88fa5382004c363001100e64ec928d0ae900660cd850b013500560b5823c80270f0c1d585fd0c36030c009816f12fd004e1d585fd0452186a003d4e1000e36ea004c16b0361000e00185c32249000e001923123c9000e127825b23f900060018301007a00fc00486150026000416881e2802700fc0018301007a09dc0048615009e00e400a947b036e00442e28ddd002608945f386f3003201cc03782b31c8e0ebc41f89d513be4a4c4f1895b0c3e186ca5d8a1500b900660088ced19ca00ec00c4053802237746748ced19ea042c671401580060c0401e803f2afe013c0018301007a00fc004805305a20052029c003060200f404e803e8027185402780128073013c0018301007a00fc00480390582534a01cc003060200f401f82770072013c00481cf0a8e0056008804500a6017c059806f0126005202fc053008a33d46728ce3078a08da029c0111bba33b46c18d6b1ab6367466880871695013e0018301081200f201fc00300120c0401e86150812079a00cccf50742338a00aca5f198e00546af400380060c0401e8f2f003100d60278d66803300640018035034200fc58980531b1605e46d44053800600d400c81a1007e2c4c029800900be0dd417a8301007a0f6c2e280111bba144c1e881ba80bf33a46798cdd0bc632f201fc00300320684180803d068600d40088009007e161402f858b011a0acc059806f045602446938d63034e563a048c42f0005023604a8cf5267a338a02fc01119da360c6ce8d9b012235aa01fc035000600640d085c5002200246ee808d0c3633d46ce8bc91ac500660018301007a3cbc00c40299aae331c5a48d14803300d400196af00220024180803d068600a467a8d731b3a349c02e8d95078602bcb388da902d600646b1402980060c0401e8343006a00440048ddd2d5e18540468403007600a4834968900be004401d80b3007e024668f80a31ab500a60048003006a0044b57808d00760c0401e83430c2a100c6ee802907b60bd41ba8019203e014c4bf80c68053004401d80b3007e334468f80291ab502360018301007a0d0c01a80110012377430d897f1302278c94b808d20d202541e89671142a058c3e282b100de027c26282b2811b00d400880091bba186c4c088db12fe278c180803d00da019494883d12ce228540b187c50562331c0598b4902bd022eaa888f92bba39e4b38405f87b60bd41ba901f260d01760458d9c807f161c0d5403b99d6161c676403589ca000a011c61505c9004e00481e28007002418080230006004c0488033006a361c6788d6f1a46087c2f180af13aa33546c89293162608ca01ac0090046000c0098033012217e409a83af05c20a6a019cda51a4a0b846b840138046000c00480131b0e33c46918da50bfa1422009c301007a55940118003001202442fc8033006a004c2e2805d162600fc33c803a80bb008c0018009012217e40198035060200f41ea837f03524a4401d82f5203e25fc11780a8807717e4097808d1a2900d62fc8301007a0f546c48035019100ce6748cf3011a3372009c0230006004c6c38cd51a46178c6d240138012000c0118301007a017c0088ddd0016004c02e400b99d232f401b8cdc8007002406f800b03ae30c4011800b0066000c01d85d304960024180803d013200fc04b8eeb2aca5a0c115858b2ce10266180803d07aa0dfc0cb8184812f174c01f956500a306acb418284807f17f40b581af1a2900ee1258301007a0f5401a897f0b4a5a242c58eeb1af900d61bf92931dee358417a9515203e36a2001c00b006617f47e58023060200f4150812727fe09140018a8f1a46369425b8da680075a0c01a85d30bfa000c30e8981252e269c0fb8d1c8007174c2f885a52bba25fc4c080f3252e034c4d38d27092e18240f984e1088e000a01ac5f11b2636a46b085cf07a2231c6808679016a1cc43e2816301e6125c3048e6f2b66034c001c00302a100ce0048cf1001202640048cf100460024180803d19e633740d795650abd002e004861503c6)))) (q (q (ReplayFast.packedGroup 6 0xecc0098a751b12361c39b959b01b6408c4f3816907f60262009c829079a17f40c985211abe03241e983792526278c0ee81bd056a5662003c009001617f4008800703ae00040fa8013017635246688d8d08022d2a009c007001207d400081d7001600b400985fd02c22d2c4bf89812526236c77b8028800f002400585fd0022005415096d91dba075c05880b3003636746688b4b000e12ba00dc00103660144060809302e2161c0478d3e802b13cc004800b00365b64058802d0182005404985871ac601346af402d9dba002200dc0110085005669e8d2b002a34ca009cd451aae3334a0a8d808013002400581b3017e359c2fe84f31ade2d2c4bf9293033e00046a084c11ae22fec00940098002004c00585fd003600b40048d451a9e0ebc1978f2f1a990026016801b0016004c2fe83a9005e011400480331e3e355a019c00b0bfa0ea4016802f008a00240198d5f09823582019c01b1e3e004a017c0131e5e006a016c01b00160f0c00085fd002200b46a28d490ba200bc6a68b4b05c202d44bf8d1301e64a4c1b78ef71a7d00be00d80ff002500b600d800b002617f400883a901fe00b46c18d870012011c6ab402d801617f45a5811f0ba2002c009801b075203fc1e185fd016a1874079897f13164a4c454861f2be6058c1b08369005a357c17081cf1a2900b613089e5010a33da00dc4f300360004017401b89e6006c00585fd01a60b6c0628da48037004400d8d3509e6012200dc0010026002c01684f3003635341708d12803717f41d480090066006c02540338bfa03841698bfb1a2900be0818016805b0584009c00b0bfa004400080530026362c6ce8d731aa217441e183a90012358c0168da709820b8405a8da9056e349a016c00b0bfa00446ce80011aa20ea40048d631b1600b4693802f1b52026c6bf82dd059a343a017c0111b16002c1118cd9013a106402e402d801617f40088d9d000235441d48009047e358a009c053001617f41e880131ace02fc2e892911aa600b46b78b4b2a1625fc3e290190a2a0c2c68b402d8002004c6a080bf1ace002c0168d71076a00d4009800b017e4a446a98d6700be014a016c0130016359c05f92911aa6014c82e82230059004e0298001001617f40088013015600bc6a28d8301660ea4013892f12fe57cc30d83690b160ab2017c0130002002c279802f1a9a030c6a7402f89e6004c0558053001617f41d4804500ca018c01980c3043e00bc4ea4065a52207fc0618d5e80c7002c02fc5fd20320322013c04f2c6e0d8404a40138016014c00980b3004e361c023c261008d009e009800b0166014c0d980b88027002c02980010bfa00442e884f3004e35249488b4b1a7e25fc130804f0026344a013c00b0bfa00441d480271b322d2c170897f00f6347c80c8d5a804f0ea42e8800b004e0b1c01785d1001617f4983402fa522013c04a801305ed009e0828027005e035a013c00b25220ea42e883d1054217f41418261198e357c52f8026806b345c043803480a7014c69e8d7309e601e2029c00b012213cc06f805300ea34c2029c00b0ba201cc2e880dd001617f400b8a511a720ea45a582e1016a231ca85897f130226143b287330e6a1d9c949804f0c3e018c04a40279696009c05a88c72a1625fc4c089850ece1d9439987352526018c30f402d9992345c5a4805f0139002e0088001005a019c6748ced19c217e4035805319e21304679806519ea075c0e7800a80cb019c674801119da17e40298cf11696260446d897f13c6000467084c119e600b403589d919c609840eb806480d700b40eb806719be004467685f919d20004670802d197a014c67885211696130467a898119e6236c2ed806b19d5014e0168fdd00ce00b444395e100a5019e0e8802c80c3039c6c540458022366406780ba805b0004008802d008a33a46768ce519c217e40308cdf00ce33c42608cf3058e01f2033c04500c2337c0338f2f19e9019e022806119be00046708ce5002233b4674802d0072338c168822319ba33cc04d8ce705ba0b3466d4061808a33942798060808b072c016404381ba3672016c61503c601140008011033213cc03883e10202010c6a08cc51a9a35146a483ad05c217e4689832f005a353c39880d12d56121c6a8404382020f8400880431ace02fc6b78cc90bf213045a580371ae225fc68b836f015e278c056848700cd010e00880b7008602dc07680eb01ae17e40778b4b006e26044c588db115215d468a82e3040e06b2077c0d71a4606042f188db1b4a24c42ba957d1abd03b605b80d7020200bc075c0471b0d00be2fc8b4b12fe26044f188db03022d24693815f005e0bfa06bccc105c2335205bcf73016d033e2608d9a816f00b43988045002202dcb558d9c816f02dc0168731008a17e406780d72d56039e6d384c11b51033e1f081010332004406889a0816f00b4398810107c206640228011199a334466a85f90982335cb5580d1090e3362038c4f3019e02dc0388d17041a34b2038c0b7002201c402580b70bf20444070cd31006e344205bc001016e03846b380bf1ade17e426081191ae103860228011009603840248d3481c317e407080010231012e0258cc281c30384069c0d31a61038630e83c105b6031c6d240d39a72130469d40b781a6037405b80df9ace34b42908d6e81bb004469a8d990a42) (q (ReplayFast.packedGroup 6 0x38c06a82fb031616a4015401b93b2331a00cc0150bf6005c00185d50c36260446d80572da1005e0018c168027000cb3340098006005a002c003043a01b2001c00b032e00240018c2d0022073460c8013186605240028c35005230ac1f68ca5014632b2009c009000630b4008821d183a001c43f96db2b8230c416f8c1a8007002400d8013183a00240028c352522308c0018c2b2db230cc2e98019252e269c0068c30800700a40098c1d000e00240028c352522308cab68c1b03f20de41e885cf012e161c619808b0be621fc1108c5123f64cdc405800280270024009801b839a3062009c009002630acb6c8c330ba6001c13b83d5000a30d42fd847880270024003827707aa001461a822f12fe0734b008c1880133094009821d183a0b840048c308027004c6198005186a30941e285fb0052001c2a480391846006c60e82e1186203f460d836901d2391c7a6870509ea30a200dcc25003630ac0028c35005200e46118013186600840408c188043001461a80290072308c2e983a9000e584c60d8369004e24bc65a4013984a004c10e8c2d183a004438b81528027001461a8c25005200e46118013183a006c615840b02a5006e0028c35005200e461183c50752001c2e78587012a2b54aa8836106d21f14398846d1835004e6128005186a001c82e8115186230a42e896ab05c61cc4b078c1a8013094461640078016307c0098023003600240e896d5000e189401740078bf600446148007185a03244f1800d0245004e011801b00120094010802d076a174c1e785fb000a004c6148c17184a03240c880cb00d20db418381b88043008c0048025004200b601684e705b600be2728c30805b139c6124021800a004c0088007182e30946198c2d05a6008460e822d1855008e011800903963094016821d2a1900b600481cb003600940168097185600e461180812a1900b600481cd001600b46198bdb2a1d00b661282db1861008e0e680088037001400d8c35000a0704004401b805a00140048025005e008c66c95fd1b2a17a42e983c1018e00c400d861c8063002401283b50602001428381c90b3224c4ae785bd07dd00be002802d1b5200240178d7305a60b6c69383bd1b4d00be00281d11869008601085da805b00140098c348047002400281cb186900260058c190012533200cc5fd007500260cb8019004600242e4800d002a4a446114023985a05240084019803200242728011185a00f46158c21012e30ca00cc0190046002200cc0b1002a0f440088c2d1856307c2c38ab5055e577200bc00519b1002660f80150012005c61980591861005e61886252daa0e3413d4015800a30d2004cc1f000f001461a8c310a4230a2002c00100163084004800b002a421c00380170009001e00a9087000e00b410e85f9002a30c42608019185100b600a9087043a17e40038097005a00141808d9105b600cc699402d9b0213046c84007802a0e146194005801600b4002801506ca001cad48c64805b001c00a90871ade00540168007185a17e41c2802f003200c40d78d168033016ca5f8613032e089c00c84970bda0f9407280811646130c4e7817f04021c8438881c500fe04c4195817480671fac13b80a8805b001c00a8c2d070a00b2018c007070a35c2017cd67098235c2016cca1012e3272010c8db0241005e0108c30802b001c2e440098016599c003d565002a005c25d844d000e002460b4017802e00b400a401783060052004c0151fba00240e8826b002d002600a94cf048e0022016c4b90011005600a81d1005a307c798819c805b3f746184015802a00b401e802f1fba075c0028c2d186217e41ec8c21012e130443a8f31185630a430784e1062a1db41018089014a101c0e287b4805f00b40eb8c32802b005401781d1183d00be00a81d1183a005416a8fdd03a230c200ac8751fea049c0008fdd006600b400a8d131a9e33846a68d49006234fa00ac1871fba00546798cdd19e233b41da86ff0bf2160200ac02f002a075c60e4015876a209c1e685fd1fba09cc0d78014806734e466f8d3b1a5634d46888031834e269a00acd99002a357a017c3cd1a4a366c6b08273076205ac7f28014805b002ca664029807e308200dc5f90a6d005e14f8c1e802b064c046400b89ce0026008800b0bfa001c00480bb1b3600546cc800109823522004c009002e01dc00b80130012006cab28d308037004c0048017000235140038d8910ea025c6c080151b0e29d400580bd0b0a183c7fa80a10112355c1b08340802f005400080070012002c2fe80171a9e353419781d7028d005e00a8013000e002400585fd10ea005c2608ff51abe3bdc94980c8802f17f45a58ff512fe285c6b0401580263f740044013800e002400580110026367400a8d3503ae366c018954919a10056004800b0026001c0088d9d0bfa00440008d49008a366c1da83d10176032494989e3001a06f4acc80831ab5004e00080070156002400585fd00260f5400a8d451aa2024c5a58d3f12fe0de4aa7401589e6001c00585fd00c2002400984f303ae0024003800b002a36246c38ccd00de552468d40158bfa16e400a84c119aa178c691401599ae00dc692401389e600040098d451aa235342908016802713cc003800b0bfa018400484f30016001c2fe80d30026075c06c401380164a4400380ab0012) (ReplayFast.packedGroup 3 0x2c0094005801600640118009002a17ec00d85d50c3625fc4c089e311b630cc0918c2d000a17a40e4401b802a17ec00c8023000600942e983b50c36260446d9297107a1e5400d8c2d000a141c2f4859927ca5be402a81590336052200dc0230012005401285d30bf6186c4bf89e30006006a004c023002600242ea8379002a17ec30d89811866007c94b8c1d134e30c444382ce803f001c10e801f12f100260098027076a002402080210bf6000c6608509019a33342728cd480431bcc00180070c2a00340108ccd0dfa3352013c023004b000c66b4021941e0082011c0192db2004a010c1e103320f6c13b92bb074e))) (q (ReplayFast.packedGroup 2 0x3d340098c2a8007002400a80050b0a0044616858b000630cc2fd80071852178c06484c1183a013c61890bf1831000e0088c2d0bf6000c66b8ccd1996118c260897f19aa278c36c89d90872331c0068cc8802717a420e809e8013002c004887f000e570400296d90266087400180a7183a306c02b82688013) (q (ReplayFast.packedGroup 1 0x46174003801e0006000800b0052002c00b8005001200540018c332bfa17ec006821d185a0044003801d1855004660e81af186100362ea85850a92) (ReplayFast.packedGroup 0 0x300020012001c4e30005000600081d8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41223 : (runProg 6 (evenMask 217) (s41223,get4 s41223 0) p41223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h76 h80 h82 h88 h94 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3087 124),(R Z6382 u82 82),(R u1 Z3 1)⟩,⟨Z906,(R Z3988 u8 8),(R (R Z7560 u64 64) u82 82),Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4702,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z5330,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3305,(R Z6568 u64 64),(R u65 Z130 65)⟩,⟨Z1091,(R (R Z4096 u12 12) u76 76),Z7835,Z1091⟩,⟨Z1858,(R Z4820 u8 8),Z1858,Z1858⟩,⟨Z2548,Z5514,Z2548,Z2548⟩⟩,⟨⟨Z334,Z3503,Z6770,Z334⟩,⟨Z1307,Z4292,Z1307,Z1307⟩,⟨Z2083,(R (R Z4942 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2750,Z5988,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3759,Z7165,Z558⟩,⟨(R u124 Z1454 124),Z4478,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2240,(R (R Z5022 u12 12) u76 76),Z2240,Z2240⟩,⟨(R Z2888 u88 88),Z6154,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u124 Z3103 124),Z6424,(R u65 Z24 65)⟩,⟨Z979,(R Z4024 u8 8),(R Z7631 u64 64),Z979⟩,⟨Z1755,(R (R (R Z4738 u8 8) u12 12) u76 76),Z1755,Z1755⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5358,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z190,Z3331,Z6630,Z190⟩,⟨Z1148,(R (R Z4119 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1924,(R Z4857 u8 8),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z5610,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3585,Z6834,(R u104 (R u80 Z388 80) 104)⟩,⟨(R Z1356 u94 94),Z4332,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2156,(R (R Z4961 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2779,Z6020,Z2779,Z2779⟩⟩,⟨⟨(R Z693 u16 16),Z3810,(R Z7256 u64 64),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z4535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2282 124),(R (R Z5049 u12 12) u76 76),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z2970 u60 60),Z6196,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3183,Z6508,(R u1 Z41 1)⟩,⟨(R u24 Z996 24),(R (R Z4056 u12 12) u76 76),Z7736,(R u24 Z996 24)⟩,⟨Z1799,(R Z4767 u8 8),Z1799,Z1799⟩,⟨(R u49 Z2497 49),Z5419,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3384,Z6664,Z267⟩,⟨Z1192,Z4196,Z1192,Z1192⟩,⟨Z1969,(R (R Z4906 u12 12) u76 76),Z1969,Z1969⟩,⟨(R Z2652 u60 60),Z5734,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z465,Z3637,Z6865,Z465⟩,⟨Z1383,Z4372,Z1383,Z1383⟩,⟨Z2185,(R (R Z4980 u12 12) u76 76),Z2185,Z2185⟩,⟨(R u103 Z2816 103),Z6062,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3849,Z7363,(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),Z4599,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z5137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2992,(R Z6240 u82 82),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3259,Z6541,(R u1 Z92 1)⟩,⟨Z1025,(R (R Z4074 u12 12) u76 76),Z7777,Z1025⟩,⟨Z1834,(R Z4795 u8 8),Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z5453,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3456,Z6696,Z291⟩,⟨(R u24 Z1216 24),Z4248,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z4924 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2677,Z5875,Z2677,Z2677⟩⟩,⟨⟨(R Z511 u76 76),Z3677,(R Z7008 u64 64),(R Z511 u76 76)⟩,⟨Z1413,Z4418,Z1413,Z1413⟩,⟨Z2219,(R (R Z5000 u12 12) u76 76),Z2219,Z2219⟩,⟨Z2840,Z6102,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3879,(R Z7517 u82 82),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1593 93),Z4659,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z5309,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3035 124),Z6288,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3091 124),(R Z6390 u82 82),(R u1 Z8 1)⟩,⟨Z941,(R Z3994 u8 8),Z7582,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5339,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u124 Z3309 124),Z6580,(R (R Z163 u8 8) u12 12)⟩,⟨Z1102,(R (R Z4102 u12 12) u76 76),(R Z7848 u64 64),Z1102⟩,⟨(R u104 Z1862 104),(R Z4828 u8 8),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2553 113),Z5526,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3519,(R Z6800 u82 82),(R u103 Z341 103)⟩,⟨Z1321,Z4306,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z4947 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2762,Z5996,Z2762,Z2762⟩⟩,⟨⟨(R Z562 u76 76),Z3763,Z7175,(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),Z4491,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,(R (R Z5027 u12 12) u76 76),Z2244,Z2244⟩,⟨(R u113 Z2921 113),(R Z6165 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3121 29) 45),Z6432,(R u65 Z28 65)⟩,⟨Z983,(R Z4035 u8 8),Z7698,Z983⟩,⟨Z1760,(R (R (R Z4742 u8 8) u12 12) u76 76),Z1760,Z1760⟩,⟨(R u80 Z2474 80),Z5363,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z194,Z3339,Z6638,Z194⟩,⟨(R u24 Z1153 24),Z4136,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1947 u40 40),(R Z4872 u8 8),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2603 113),Z5616,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3595,Z6841,(R u104 (R u80 Z397 80) 104)⟩,⟨Z1362,Z4336,Z1362,Z1362⟩,⟨Z2161,(R (R Z4966 u12 12) u76 76),Z2161,Z2161⟩,⟨Z2783,(R Z6026 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z708 80),Z3817,(R Z7286 u64 64),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z4547,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R (R Z5056 u12 12) u76 76),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2976 124),Z6208,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3206 u94 94),Z6516,(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),(R (R Z4061 u12 12) u76 76),Z7748,(R u24 Z1000 24)⟩,⟨(R u103 Z1810 103),(R Z4777 u8 8),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2505 49),Z5427,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z272,Z3405,Z6674,Z272⟩,⟨(R Z1197 u88 88),Z4212,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z4910 u12 12) u76 76),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u124 Z2662 124),Z5770,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3644,(R Z6873 u64 64),(R Z483 u12 12)⟩,⟨Z1395,Z4382,Z1395,Z1395⟩,⟨Z2189,(R (R Z4985 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2820,Z6074,Z2820,Z2820⟩⟩,⟨⟨Z776,Z3855,(R Z7391 u64 64),Z776⟩,⟨(R u29 Z1565 29),Z4604,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z5192,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,Z6252,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3291 124),Z6546,(R u1 Z102 1)⟩,⟨(R (R Z1038 u82 82) u88 88),(R (R Z4078 u12 12) u76 76),(R Z7786 u64 64),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1846,(R Z4803 u8 8),Z1846,Z1846⟩,⟨(R u113 Z2521 113),Z5459,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z3463,(R Z6706 u64 64),Z295⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4254,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z4928 u12 12) u76 76),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2708 113),Z5956,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z530,Z3718,(R Z7035 u64 64),Z530⟩,⟨Z1424,Z4442,Z1424,Z1424⟩,⟨Z2224,(R (R Z5005 u12 12) u76 76),Z2224,Z2224⟩,⟨(R u24 Z2853 24),Z6118,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z3883,(R Z7524 u82 82),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1606,Z4671,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z5316,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3042,(R Z6350 u82 82),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3095 124),(R (R Z6398 u64 64) u82 82),(R u1 Z15 1)⟩,⟨Z960,(R Z4002 u8 8),(R Z7596 u64 64),Z960⟩,⟨Z1729,Z4720,Z1729,Z1729⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5345,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3318,Z6588,(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1111 24),(R (R Z4106 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,(R Z4837 u8 8),Z1871,Z1871⟩,⟨Z2575,Z5545,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z345 103),Z3550,Z6809,(R u103 Z345 103)⟩,⟨Z1328,Z4314,Z1328,Z1328⟩,⟨Z2133,(R (R Z4952 u12 12) u76 76),Z2133,Z2133⟩,⟨Z2770,Z6004,Z2770,Z2770⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3773,(R Z7202 u82 82),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z4500,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5038 u12 12) u76 76),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),Z6172,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3151 93) 109),Z6444,(R u65 Z32 65)⟩,⟨Z988,(R Z4047 u8 8),(R Z7722 u64 64),Z988⟩,⟨Z1765,(R (R (R Z4747 u8 8) u12 12) u76 76),Z1765,Z1765⟩,⟨(R u80 Z2480 80),Z5378,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3353,(R Z6650 u64 64),(R u65 Z232 65)⟩,⟨Z1160,Z4156,Z1160,Z1160⟩,⟨Z1956,(R Z4887 u8 8),Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z5666,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z429,Z3615,(R Z6847 u64 64),Z429⟩,⟨Z1368,Z4348,Z1368,Z1368⟩,⟨Z2175,(R (R Z4970 u12 12) u76 76),Z2175,Z2175⟩,⟨Z2787,Z6034,Z2787,Z2787⟩⟩,⟨⟨(R Z722 u94 94),Z3823,(R Z7318 u82 82),(R Z722 u94 94)⟩,⟨(R u29 Z1505 29),Z4556,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5072,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2984 124),Z6216,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3211,Z6524,(R u65 Z66 65)⟩,⟨Z1004,(R (R Z4065 u12 12) u76 76),Z7752,Z1004⟩,⟨Z1820,(R Z4785 u8 8),Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z5434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3424,Z6681,Z281⟩,⟨(R u24 Z1202 24),Z4220,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z4915 u12 12) u76 76),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2667,Z5777,Z2667,Z2667⟩⟩,⟨⟨Z502,Z3651,(R Z6882 u64 64),Z502⟩,⟨Z1403,Z4388,Z1403,Z1403⟩,⟨Z2199,(R (R Z4990 u12 12) u76 76),Z2199,Z2199⟩,⟨(R u103 Z2827 103),Z6082,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z811 80),Z3866,(R Z7494 u82 82),(R u80 Z811 80)⟩,⟨(R u29 Z1569 29),Z4616,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),Z5207,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3026 124),Z6266,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3295 124),Z6554,(R u65 Z116 65)⟩,⟨Z1042,(R (R Z4083 u12 12) u76 76),(R Z7795 u64 64),Z1042⟩,⟨(R u104 Z1850 104),(R Z4809 u8 8),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2525 49),Z5469,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z299,Z3489,Z6721,Z299⟩,⟨(R u29 Z1266 29),Z4260,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z4933 u12 12) u76 76),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2731,Z5964,Z2731,Z2731⟩⟩,⟨⟨(R Z536 u12 12),Z3726,(R Z7089 u82 82),(R Z536 u12 12)⟩,⟨Z1440,Z4448,Z1440,Z1440⟩,⟨Z2231,(R (R Z5010 u12 12) u76 76),Z2231,Z2231⟩,⟨(R u104 Z2869 104),Z6132,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3950,(R Z7533 u82 82),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),Z4679,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2364 109),Z5321,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3079 124),(R Z6362 u82 82),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3099 124),Z6410,(R u65 Z20 65)⟩,⟨Z969,(R Z4014 u8 8),(R Z7617 u64 64),Z969⟩,⟨Z1736,(R (R (R Z4734 u8 8) u12 12) u76 76),Z1736,Z1736⟩,⟨(R (R Z2457 u16 16) u40 40),Z5351,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z183,Z3323,Z6596,Z183⟩,⟨(R (R (R Z1143 u82 82) u88 88) u94 94),(R (R Z4115 u12 12) u76 76),(R (R (R Z1143 u82 82) u88 88) u94 94),(R (R (R Z1143 u82 82) u88 88) u94 94)⟩,⟨(R u109 Z1905 109),(R Z4849 u8 8),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z5588,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3574,Z6829,(R u80 Z381 80)⟩,⟨Z1343,Z4319,Z1343,Z1343⟩,⟨Z2150,(R (R Z4956 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2775,Z6012,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3795,Z7225,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z4520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2271 124),(R (R Z5043 u12 12) u76 76),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),Z6496,(R u1 Z37 1)⟩,⟨Z992,(R (R Z4052 u12 12) u76 76),Z7730,Z992⟩,⟨(R Z1788 u39 39),(R Z4754 u8 8),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2492 49),Z5399,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z256,Z3372,Z6656,Z256⟩,⟨Z1167,Z4184,Z1167,Z1167⟩,⟨(R u104 Z1963 104),(R Z4899 u8 8),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2626,Z5713,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3620,Z6853,(R u65 Z446 65)⟩,⟨Z1378,Z4356,Z1378,Z1378⟩,⟨Z2180,(R (R Z4975 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2805,Z6050,Z2805,Z2805⟩⟩,⟨⟨(R Z746 u16 16),Z3830,(R Z7331 u64 64),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z4584,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z5100,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2988 124),Z6228,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z3235 u64 64),(R Z6532 u64 64),Z88⟩,⟨(R u24 Z1008 24),(R (R Z4070 u12 12) u76 76),(R Z7762 u64 64),(R u24 Z1008 24)⟩,⟨Z1827,(R Z4789 u8 8),Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z5441,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z3451,(R Z6688 u64 64),Z287⟩,⟨(R u24 Z1208 24),Z4239,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2016 103),(R (R Z4920 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2671 124),Z5848,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3671,(R (R Z6958 u64 64) u82 82),(R Z506 u76 76)⟩,⟨Z1409,Z4406,Z1409,Z1409⟩,⟨Z2210,(R (R Z4995 u12 12) u76 76),Z2210,Z2210⟩,⟨Z2831,Z6092,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z818 80),Z3875,(R Z7499 u82 82),(R u80 Z818 80)⟩,⟨(R u93 Z1583 93),Z4651,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2335 45),Z5221,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3031 124),Z6274,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3300,Z6562,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R (R Z4087 u12 12) u76 76),(R Z7826 u64 64),(R u93 Z1076 93)⟩,⟨Z1854,(R Z4814 u8 8),Z1854,Z1854⟩,⟨(R u49 Z2529 49),Z5499,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3496,(R Z6747 u64 64),(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),Z4270,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2071 104),(R (R Z4938 u12 12) u76 76),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2743,(R Z5976 u82 82),Z2743,Z2743⟩⟩,⟨⟨Z554,Z3735,Z7131,Z554⟩,⟨(R u124 Z1446 124),Z4466,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2236,(R (R Z5015 u12 12) u76 76),Z2236,Z2236⟩,⟨Z2877,Z6144,Z2877,Z2877⟩⟩,⟨⟨Z894,(R Z3980 u8 8),(R Z7547 u82 82),Z894⟩,⟨Z1659,Z4691,Z1659,Z1659⟩,⟨(R u45 Z2383 45),Z5326,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3083 124),(R Z6374 u82 82),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3088 124),(R Z6384 u82 82),(R u1 Z4 1)⟩,⟨Z907,(R Z3990 u8 8),(R (R Z7563 u64 64) u82 82),Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2398 45),Z5335,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z139,Z3306,Z6574,Z139⟩,⟨Z1095,(R (R Z4098 u12 12) u76 76),Z7844,Z1095⟩,⟨Z1859,(R Z4822 u8 8),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z5517,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3505,(R Z6778 u64 64),(R u103 Z335 103)⟩,⟨Z1310,Z4294,Z1310,Z1310⟩,⟨(R u45 Z2084 45),(R (R Z4943 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2751,Z5990,Z2751,Z2751⟩⟩,⟨⟨(R Z559 u76 76),Z3760,(R Z7169 u64 64),(R Z559 u76 76)⟩,⟨(R u124 Z1457 124),Z4480,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2241,(R (R Z5023 u12 12) u76 76),Z2241,Z2241⟩,⟨Z2893,Z6156,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z3104 124),Z6426,(R u65 Z25 65)⟩,⟨Z980,(R Z4027 u8 8),Z7688,Z980⟩,⟨Z1756,(R (R (R Z4739 u8 8) u12 12) u76 76),Z1756,Z1756⟩,⟨(R u80 Z2468 80),Z5359,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z191 u76 76),Z3333,Z6632,(R Z191 u76 76)⟩,⟨(R u24 Z1149 24),(R (R Z4120 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,(R Z4858 u8 8),Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z5611,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3589,Z6836,(R u80 Z390 80)⟩,⟨(R (R Z1358 u82 82) u94 94),Z4333,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2157,(R (R Z4962 u12 12) u76 76),Z2157,Z2157⟩,⟨Z2780,Z6022,Z2780,Z2780⟩⟩,⟨⟨(R Z694 u16 16),Z3811,(R Z7264 u64 64),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z4536,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2290 u76 76),(R (R Z5050 u12 12) u76 76),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2972 u60 60),Z6198,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3195,Z6510,(R u1 Z42 1)⟩,⟨Z997,(R (R Z4058 u12 12) u76 76),Z7738,Z997⟩,⟨Z1800,(R Z4771 u8 8),Z1800,Z1800⟩,⟨(R u49 Z2498 49),Z5422,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3385,Z6666,(R Z268 u8 8)⟩,⟨Z1193,Z4200,Z1193,Z1193⟩,⟨Z1975,(R (R Z4907 u12 12) u76 76),Z1975,Z1975⟩,⟨(R Z2653 u60 60),Z5743,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z466,Z3639,Z6866,Z466⟩,⟨Z1386,Z4374,Z1386,Z1386⟩,⟨Z2186,(R (R Z4981 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2817,Z6064,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z757 80),Z3850,(R Z7369 u64 64),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),Z4600,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z5153,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,Z6242,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3260,Z6542,(R u1 Z99 1)⟩,⟨Z1035,(R (R Z4075 u12 12) u76 76),Z7779,Z1035⟩,⟨Z1838,(R Z4798 u8 8),Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z5454,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3458,(R Z6698 u64 64),Z292⟩,⟨(R u24 Z1219 24),Z4250,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z4925 u12 12) u76 76),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u49 Z2682 49),Z5926,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3708,(R Z7021 u64 64),Z512⟩,⟨Z1414,Z4422,Z1414,Z1414⟩,⟨Z2220,(R (R Z5001 u12 12) u76 76),Z2220,Z2220⟩,⟨Z2841,Z6106,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3880,(R Z7520 u82 82),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1594 93),Z4660,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z5312,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3037,(R Z6290 u64 64),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3092 124),(R Z6392 u82 82),(R u1 Z9 1)⟩,⟨Z957,(R Z3995 u8 8),Z7585,Z957⟩,⟨Z1712,Z4716,Z1712,Z1712⟩,⟨(R u109 Z2420 109),Z5340,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3310,Z6582,(R Z164 u8 8)⟩,⟨Z1105,(R (R Z4103 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u104 Z1863 104),(R Z4833 u8 8),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2554 113),Z5532,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3545,(R Z6801 u82 82),(R u103 Z342 103)⟩,⟨Z1322,Z4308,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z4948 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2764,Z6001,Z2764,Z2764⟩⟩,⟨⟨(R Z563 u76 76),Z3764,Z7177,(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),Z4494,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,(R (R Z5028 u12 12) u76 76),Z2247,Z2247⟩,⟨(R u113 Z2928 113),(R Z6166 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3141 93) 109),Z6434,(R u65 Z29 65)⟩,⟨Z984,(R Z4036 u8 8),(R Z7704 u64 64),Z984⟩,⟨Z1761,(R (R (R Z4744 u8 8) u12 12) u76 76),Z1761,Z1761⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5375,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3341,Z6640,(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),Z4140,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1949,(R Z4874 u8 8),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z5634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3596,Z6842,(R u1 Z408 1)⟩,⟨Z1363,Z4343,Z1363,Z1363⟩,⟨Z2166,(R (R Z4967 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2784,(R Z6027 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z710 80),Z3818,(R Z7291 u64 64),(R u80 Z710 80)⟩,⟨(R u29 Z1502 29),Z4548,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z5059,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,Z6210,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3207 u94 94),Z6518,(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),(R (R Z4062 u12 12) u76 76),Z7749,(R u24 Z1001 24)⟩,⟨Z1811,(R Z4782 u8 8),Z1811,Z1811⟩,⟨(R u113 Z2506 113),Z5431,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3413,Z6676,(R Z273 u8 8)⟩,⟨(R Z1198 u88 88),Z4216,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z4911 u12 12) u76 76),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u124 Z2663 124),Z5772,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z491,Z3645,Z6876,Z491⟩,⟨Z1396,Z4383,Z1396,Z1396⟩,⟨Z2191,(R (R Z4986 u12 12) u76 76),Z2191,Z2191⟩,⟨(R u103 Z2821 103),Z6076,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z805 80),Z3856,(R Z7394 u64 64),(R u80 Z805 80)⟩,⟨(R u29 Z1566 29),Z4608,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z5193,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3020 u60 60),Z6254,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3292,Z6548,(R u1 Z103 1)⟩,⟨(R Z1039 u82 82),(R (R Z4079 u12 12) u76 76),Z7789,(R Z1039 u82 82)⟩,⟨Z1847,(R Z4804 u8 8),Z1847,Z1847⟩,⟨Z2522,Z5464,Z2522,Z2522⟩⟩,⟨⟨Z296,Z3465,(R Z6708 u64 64),Z296⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4256,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z4930 u12 12) u76 76),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2713 113),Z5958,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,Z3719,Z7042,Z531⟩,⟨(R (R Z1437 u12 12) u60 60),Z4443,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2225,(R (R Z5006 u12 12) u76 76),Z2225,Z2225⟩,⟨(R (R Z2861 u40 40) u64 64),Z6120,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,(R Z7525 u82 82),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),Z4672,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u109 Z2361 109),Z5317,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3043,(R Z6352 u82 82),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3096 124),(R (R Z6400 u64 64) u82 82),(R u1 Z16 1)⟩,⟨Z962,(R Z4007 u8 8),Z7598,Z962⟩,⟨Z1730,Z4730,Z1730,Z1730⟩,⟨(R u109 Z2424 109),Z5347,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z173,Z3319,Z6590,Z173⟩,⟨Z1114,(R (R Z4107 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R Z4838 u8 8),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),Z5547,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3555,Z6811,(R u103 Z346 103)⟩,⟨Z1330,Z4315,Z1330,Z1330⟩,⟨Z2136,(R (R Z4953 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2771,Z6006,Z2771,Z2771⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3780,(R (R Z7214 u64 64) u82 82),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z4508,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5040 u12 12) u76 76),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2942,(R Z6178 u82 82),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3158,(R Z6446 u64 64),(R u65 Z34 65)⟩,⟨Z989,(R Z4048 u8 8),Z7725,Z989⟩,⟨Z1773,(R (R (R Z4749 u8 8) u12 12) u76 76),Z1773,Z1773⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5380,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3355,(R Z6651 u64 64),(R u65 Z233 65)⟩,⟨Z1161,Z4164,Z1161,Z1161⟩,⟨Z1960,(R Z4888 u8 8),Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z5668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,Z6849,(R u65 Z434 65)⟩,⟨Z1369,Z4350,Z1369,Z1369⟩,⟨Z2176,(R (R Z4972 u12 12) u76 76),Z2176,Z2176⟩,⟨Z2789,Z6038,Z2789,Z2789⟩⟩,⟨⟨Z724,Z3824,(R (R Z7319 u64 64) u82 82),Z724⟩,⟨(R u29 Z1506 29),Z4564,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z5073,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2985 124),Z6218,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3232 u64 64),Z6526,(R u65 Z68 65)⟩,⟨Z1005,(R (R Z4066 u12 12) u76 76),(R Z7753 u64 64),Z1005⟩,⟨Z1821,(R Z4786 u8 8),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z5436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3427,Z6682,Z282⟩,⟨(R u24 Z1203 24),Z4231,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z4916 u12 12) u76 76),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u124 Z2668 124),Z5778,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z503,Z3656,(R Z6900 u64 64),Z503⟩,⟨Z1406,Z4396,Z1406,Z1406⟩,⟨Z2205,(R (R Z4991 u12 12) u76 76),Z2205,Z2205⟩,⟨Z2828,Z6084,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z812 80),Z3868,(R Z7495 u82 82),(R u80 Z812 80)⟩,⟨(R u93 Z1580 93),Z4618,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2332 45),Z5208,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3028 124),Z6268,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3296 124),Z6556,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z4084 u12 12) u76 76),(R Z7822 u64 64),(R u29 Z1044 29)⟩,⟨(R u104 Z1851 104),(R Z4811 u8 8),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2526 49),Z5475,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3491,Z6722,Z300⟩,⟨Z1278,Z4262,Z1278,Z1278⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z4935 u12 12) u76 76),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2734,Z5966,Z2734,Z2734⟩⟩,⟨⟨(R Z537 u12 12),Z3729,(R (R Z7094 u64 64) u82 82),(R Z537 u12 12)⟩,⟨Z1441,Z4452,Z1441,Z1441⟩,⟨Z2232,(R (R Z5011 u12 12) u76 76),Z2232,Z2232⟩,⟨Z2871,Z6134,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3974 u8 8) u12 12) u76 76),(R Z7536 u82 82),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),Z4680,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2365 109),Z5322,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3080 124),(R Z6364 u82 82),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3100 124),Z6414,(R u65 Z21 65)⟩,⟨Z970,(R Z4015 u8 8),Z7625,Z970⟩,⟨Z1737,(R (R (R Z4735 u8 8) u12 12) u76 76),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z5352,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3324,(R Z6598 u64 64),Z186⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4116 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1906 109),(R Z4850 u8 8),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z5592,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3575,Z6830,(R u104 Z383 104)⟩,⟨Z1349,Z4320,Z1349,Z1349⟩,⟨Z2151,(R (R Z4957 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2776,Z6014,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3797,(R Z7226 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z4527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2274 124),(R (R Z5045 u12 12) u76 76),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z2967 u60 60),Z6190,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3180 u64 64),Z6498,(R u1 Z38 1)⟩,⟨Z993,(R (R Z4053 u12 12) u76 76),(R Z7731 u64 64),Z993⟩,⟨Z1789,(R Z4763 u8 8),Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z5404,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z264,Z3373,Z6658,Z264⟩,⟨Z1186,Z4186,Z1186,Z1186⟩,⟨(R u104 Z1964 104),(R Z4903 u8 8),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2628,Z5718,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3632,(R Z6855 u64 64),(R u65 Z447 65)⟩,⟨Z1380,Z4364,Z1380,Z1380⟩,⟨Z2182,(R (R Z4977 u12 12) u76 76),Z2182,Z2182⟩,⟨(R Z2810 u39 39),Z6052,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z747 u16 16),Z3842,(R Z7352 u64 64),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z4588,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z5109,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2989,(R Z6230 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,Z6533,(R u1 Z89 1)⟩,⟨Z1009,(R (R Z4071 u12 12) u76 76),(R Z7765 u64 64),Z1009⟩,⟨Z1828,(R Z4792 u8 8),Z1828,Z1828⟩,⟨(R u113 Z2514 113),Z5442,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z288,Z3452,Z6690,Z288⟩,⟨(R u24 Z1210 24),Z4240,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2021 103),(R (R Z4921 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2672 124),Z5852,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3672,(R Z6970 u64 64),(R Z507 u76 76)⟩,⟨Z1410,Z4408,Z1410,Z1410⟩,⟨Z2211,(R (R Z4996 u12 12) u76 76),Z2211,Z2211⟩,⟨(R u103 Z2832 103),Z6094,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3876,(R (R Z7500 u64 64) u82 82),(R u80 Z819 80)⟩,⟨(R u93 Z1590 93),Z4652,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),Z5237,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3032 124),Z6276,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3301 124),(R Z6565 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R (R Z4088 u12 12) u76 76),(R Z7829 u64 64),(R u93 Z1077 93)⟩,⟨(R u104 Z1855 104),(R Z4815 u8 8),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2530 49),Z5501,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3498,Z6757,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z4274,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2072 104),(R (R Z4939 u12 12) u76 76),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2745,Z5978,Z2745,Z2745⟩⟩,⟨⟨Z555,Z3739,(R Z7136 u64 64),Z555⟩,⟨(R u124 Z1448 124),Z4468,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2237,(R (R Z5017 u12 12) u76 76),Z2237,Z2237⟩,⟨(R u104 Z2878 104),Z6146,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z903,(R Z3983 u8 8),(R (R Z7551 u64 64) u82 82),Z903⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4692,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),Z5327,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3084 124),(R Z6376 u82 82),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3089 124),(R Z6386 u82 82),(R u1 Z5 1)⟩,⟨Z908,(R Z3991 u8 8),(R (R Z7565 u64 64) u82 82),Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4707,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z5336,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,(R u124 Z3307 124),Z6576,Z141⟩,⟨(R u24 Z1096 24),(R (R Z4099 u12 12) u76 76),Z7846,(R u24 Z1096 24)⟩,⟨Z1860,(R Z4826 u8 8),Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z5521,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3506,(R Z6795 u82 82),(R u103 Z336 103)⟩,⟨Z1311,Z4298,Z1311,Z1311⟩,⟨(R u45 Z2090 45),(R (R Z4945 u12 12) u76 76),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2754,Z5992,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),Z3761,(R Z7171 u64 64),(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),Z4487,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2242,(R (R Z5024 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u49 Z2895 49),Z6158,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3105,Z6428,(R u65 Z26 65)⟩,⟨Z981,(R Z4032 u8 8),Z7690,Z981⟩,⟨Z1758,(R (R (R Z4740 u8 8) u12 12) u76 76),Z1758,Z1758⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5361,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩⟩,⟨⟨(R Z192 u76 76),Z3335,Z6634,(R Z192 u76 76)⟩,⟨(R u24 Z1151 24),Z4123,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,(R Z4862 u8 8),Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z5613,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3591,(R Z6838 u64 64),(R u104 Z392 104)⟩,⟨(R (R Z1359 u82 82) u94 94),Z4334,(R (R Z1359 u82 82) u94 94),(R (R Z1359 u82 82) u94 94)⟩,⟨Z2158,(R (R Z4964 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2781,Z6024,Z2781,Z2781⟩⟩,⟨⟨(R Z695 u16 16),Z3813,(R Z7277 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z4538,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),(R (R Z5052 u12 12) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2973 124),Z6200,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3201,Z6512,(R u1 Z43 1)⟩,⟨Z998,(R (R Z4059 u12 12) u76 76),Z7739,Z998⟩,⟨(R u103 Z1808 103),(R Z4773 u8 8),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2499 49),Z5424,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3388,Z6668,(R Z269 u8 8)⟩,⟨(R Z1195 u88 88),Z4206,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z4908 u12 12) u76 76),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2654 u60 60),Z5757,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z478,Z3641,Z6867,Z478⟩,⟨Z1391,Z4378,Z1391,Z1391⟩,⟨Z2187,(R (R Z4982 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2818,Z6066,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z758 80),Z3852,(R Z7382 u64 64),(R u80 Z758 80)⟩,⟨(R u29 Z1557 29),Z4602,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z5158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,Z6244,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3261,Z6544,(R u1 Z100 1)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z4076 u12 12) u76 76),Z7780,(R (R Z1036 u82 82) u88 88)⟩,⟨(R Z1839 u40 40),(R Z4799 u8 8),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2519 113),Z5455,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3460,(R Z6700 u64 64),Z293⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4251,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z4926 u12 12) u76 76),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u49 Z2687 49),(R Z5950 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z524,Z3710,Z7029,Z524⟩,⟨Z1415,Z4430,Z1415,Z1415⟩,⟨Z2222,(R (R Z5002 u12 12) u76 76),Z2222,Z2222⟩,⟨(R u24 Z2844 24),(R Z6114 u82 82),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z827 80),Z3881,(R (R Z7521 u64 64) u82 82),(R u80 Z827 80)⟩,⟨(R u93 Z1595 93),Z4667,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z5313,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,(R Z6291 u64 64),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3093 124),(R Z6394 u82 82),(R u1 Z11 1)⟩,⟨Z958,(R Z3996 u8 8),Z7586,Z958⟩,⟨Z1723,Z4718,Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z5341,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3314,Z6584,(R Z165 u12 12)⟩,⟨(R u24 Z1107 24),(R (R Z4104 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1864,(R Z4834 u8 8),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z5541,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3546,(R (R Z6805 u64 64) u82 82),Z343⟩,⟨Z1323,Z4310,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z4950 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2768,Z6002,Z2768,Z2768⟩⟩,⟨⟨Z564,Z3765,Z7185,Z564⟩,⟨(R u29 Z1476 29),Z4496,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,(R (R Z5036 u12 12) u76 76),Z2253,Z2253⟩,⟨(R u113 Z2933 113),(R Z6168 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3147 93) 109),Z6440,(R u65 Z30 65)⟩,⟨Z985,(R Z4042 u8 8),Z7713,Z985⟩,⟨Z1762,(R (R (R Z4745 u8 8) u12 12) u76 76),Z1762,Z1762⟩,⟨(R u104 Z2478 104),Z5376,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3351,Z6644,(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),Z4152,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1950 u40 40),(R Z4883 u8 8),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2605 113),Z5636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3613,Z6843,(R u1 Z420 1)⟩,⟨Z1364,Z4344,Z1364,Z1364⟩,⟨Z2171,(R (R Z4968 u12 12) u76 76),Z2171,Z2171⟩,⟨Z2785,(R Z6028 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z712 80),Z3820,(R Z7307 u82 82),(R u80 Z712 80)⟩,⟨(R u29 Z1503 29),Z4551,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2312 45),Z5068,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2982,Z6212,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3208 u94 94),Z6520,(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),(R (R Z4063 u12 12) u76 76),Z7750,(R u24 Z1002 24)⟩,⟨Z1815,(R Z4783 u8 8),Z1815,Z1815⟩,⟨(R u113 Z2507 113),Z5432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z275,Z3417,Z6678,Z275⟩,⟨(R Z1199 u88 88),Z4218,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z4912 u12 12) u76 76),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2664,Z5774,Z2664,Z2664⟩⟩,⟨⟨Z492,Z3647,(R Z6877 u64 64),Z492⟩,⟨Z1400,Z4385,Z1400,Z1400⟩,⟨Z2197,(R (R Z4987 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2822,Z6078,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z806 80),Z3857,(R Z7396 u64 64),(R u80 Z806 80)⟩,⟨(R u29 Z1567 29),Z4614,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z5195,Z2329,Z2329⟩,⟨(R Z3021 u60 60),Z6256,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3293,Z6550,(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),(R (R Z4080 u12 12) u76 76),(R Z7790 u64 64),(R Z1040 u88 88)⟩,⟨Z1848,(R Z4806 u8 8),Z1848,Z1848⟩,⟨(R u49 Z2523 49),Z5466,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z297,Z3467,(R Z6710 u64 64),Z297⟩,⟨Z1254,Z4258,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z4931 u12 12) u76 76),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u113 Z2714 113),Z5960,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3722,(R Z7067 u64 64),(R Z533 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),Z4444,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2229,(R (R Z5007 u12 12) u76 76),Z2229,Z2229⟩,⟨Z2867,Z6128,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,(R (R Z7530 u64 64) u82 82),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1617 24),Z4675,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2362 109),Z5318,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3044,(R Z6358 u82 82),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3097 124),Z6406,(R u1 Z18 1)⟩,⟨Z967,(R Z4009 u8 8),(R Z7604 u64 64),Z967⟩,⟨Z1731,Z4732,Z1731,Z1731⟩,⟨Z2435,Z5348,Z2435,Z2435⟩⟩,⟨⟨Z177,Z3320,Z6592,Z177⟩,⟨Z1131,(R (R Z4108 u12 12) u76 76),Z1131,Z1131⟩,⟨(R Z1894 u39 39),(R Z4839 u8 8),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2577 49),Z5553,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z347,Z3566,Z6812,Z347⟩,⟨Z1336,Z4316,Z1336,Z1336⟩,⟨Z2144,(R (R Z4954 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2773,Z6008,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3793,Z7216,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),Z4510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,(R (R Z5041 u12 12) u76 76),Z2269,Z2269⟩,⟨Z2946,(R Z6180 u82 82),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3175,(R Z6448 u64 64),Z35⟩,⟨(R u24 Z990 24),(R (R Z4050 u12 12) u76 76),(R Z7726 u64 64),(R u24 Z990 24)⟩,⟨(R Z1786 u39 39),(R (R (R Z4750 u8 8) u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2490 49),Z5381,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3357,(R Z6652 u64 64),Z244⟩,⟨Z1164,Z4168,Z1164,Z1164⟩,⟨(R u104 Z1961 104),(R Z4894 u8 8),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2616 113),Z5697,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3618,Z6850,(R u65 Z440 65)⟩,⟨Z1370,Z4352,Z1370,Z1370⟩,⟨Z2177,(R (R Z4973 u12 12) u76 76),Z2177,Z2177⟩,⟨Z2792,(R Z6046 u82 82),Z2792,Z2792⟩⟩,⟨⟨Z741,Z3825,Z7321,Z741⟩,⟨(R u29 Z1507 29),Z4566,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z5084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2986 124),Z6224,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3233 u64 64),Z6528,(R u65 Z70 65)⟩,⟨(R u24 Z1006 24),(R (R Z4067 u12 12) u76 76),(R Z7758 u64 64),(R u24 Z1006 24)⟩,⟨Z1822,(R Z4787 u8 8),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z5438,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3428,Z6683,Z283⟩,⟨(R u24 Z1205 24),Z4232,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z4917 u12 12) u76 76),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u124 Z2669 124),Z5807,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z504,Z3661,(R Z6916 u64 64),Z504⟩,⟨Z1407,Z4399,Z1407,Z1407⟩,⟨Z2206,(R (R Z4992 u12 12) u76 76),Z2206,Z2206⟩,⟨(R u103 Z2829 103),Z6086,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z813 80),Z3873,(R Z7497 u82 82),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),Z4619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),Z5213,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3029 124),Z6270,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3297 124),Z6558,(R u65 Z118 65)⟩,⟨Z1065,(R (R Z4085 u12 12) u76 76),Z7824,Z1065⟩,⟨Z1852,(R Z4812 u8 8),Z1852,Z1852⟩,⟨(R u49 Z2527 49),Z5476,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z314,Z3493,(R Z6730 u64 64),Z314⟩,⟨(R u93 Z1281 93),Z4265,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2068 104),(R (R Z4936 u12 12) u76 76),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2736,Z5968,Z2736,Z2736⟩⟩,⟨⟨Z550,Z3730,(R Z7106 u64 64),Z550⟩,⟨(R u124 Z1443 124),Z4456,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,(R (R Z5012 u12 12) u76 76),Z2233,Z2233⟩,⟨(R u104 Z2872 104),Z6136,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3975 u8 8) u12 12) u76 76),(R (R Z7538 u64 64) u82 82),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1651 80),Z4687,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2381,Z5323,Z2381,Z2381⟩,⟨(R u124 Z3081 124),(R Z6366 u82 82),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3101 124),Z6416,(R u65 Z22 65)⟩,⟨Z971,(R Z4016 u8 8),(R Z7626 u64 64),Z971⟩,⟨Z1749,(R (R (R Z4736 u8 8) u12 12) u76 76),Z1749,Z1749⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5353,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3325,(R Z6599 u64 64),(R Z188 u76 76)⟩,⟨(R (R Z1146 u82 82) u94 94),(R (R Z4117 u12 12) u76 76),(R (R Z1146 u82 82) u94 94),(R (R Z1146 u82 82) u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4852 u8 8),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z5599,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3581,Z6832,(R u80 Z384 80)⟩,⟨(R (R Z1354 u82 82) u94 94),Z4322,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2152,(R (R Z4959 u12 12) u76 76),Z2152,Z2152⟩,⟨Z2777,Z6016,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3799,Z7246,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z4528,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2276 124),(R (R Z5046 u12 12) u76 76),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2968 u60 60),Z6192,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3181 u64 64),Z6500,(R u1 Z39 1)⟩,⟨(R u24 Z994 24),(R (R Z4054 u12 12) u76 76),Z7734,(R u24 Z994 24)⟩,⟨(R Z1791 u39 39),(R Z4764 u8 8),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2494 49),Z5408,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z265,Z3375,Z6660,Z265⟩,⟨Z1187,Z4188,Z1187,Z1187⟩,⟨(R u104 Z1966 104),(R (R Z4904 u12 12) u76 76),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2650 u60 60),Z5721,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z455,Z3633,Z6863,Z455⟩,⟨Z1381,Z4367,Z1381,Z1381⟩,⟨Z2183,(R (R Z4978 u12 12) u76 76),Z2183,Z2183⟩,⟨(R Z2813 u39 39),Z6058,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z748 u16 16),Z3843,Z7355,(R Z748 u16 16)⟩,⟨Z1553,Z4595,Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z5111,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R Z6232 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3242,Z6534,(R u1 Z90 1)⟩,⟨Z1023,(R (R Z4072 u12 12) u76 76),(R Z7767 u64 64),Z1023⟩,⟨Z1832,(R Z4793 u8 8),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z5444,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3454,Z6692,Z289⟩,⟨(R u24 Z1212 24),Z4246,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2022 103),(R (R Z4922 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2673,Z5864,Z2673,Z2673⟩⟩,⟨⟨(R Z508 u76 76),Z3674,(R Z6991 u64 64),(R Z508 u76 76)⟩,⟨Z1411,Z4415,Z1411,Z1411⟩,⟨Z2212,(R (R Z4997 u12 12) u76 76),Z2212,Z2212⟩,⟨(R u103 Z2833 103),(R Z6098 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z823 80),Z3877,(R Z7512 u82 82),(R u80 Z823 80)⟩,⟨(R u93 Z1591 93),Z4655,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),Z5302,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3033 124),Z6278,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3302 124),(R Z6566 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R Z4094 u12 12) u76 76),(R Z7831 u64 64),(R u93 Z1082 93)⟩,⟨(R u104 Z1856 104),(R Z4816 u8 8),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2531 49),Z5505,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3500,(R Z6763 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),Z4280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2075 104),(R (R Z4940 u12 12) u76 76),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2748,Z5980,Z2748,Z2748⟩⟩,⟨⟨Z556,Z3756,(R Z7144 u64 64),Z556⟩,⟨Z1450,Z4472,Z1450,Z1450⟩,⟨Z2238,(R (R Z5019 u12 12) u76 76),Z2238,Z2238⟩,⟨(R u104 Z2880 104),Z6148,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z904,(R Z3984 u8 8),(R (R Z7556 u64 64) u82 82),Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),Z5328,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3085 124),(R Z6378 u82 82),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3090 124),(R Z6388 u82 82),(R u1 Z7 1)⟩,⟨Z936,(R Z3992 u8 8),Z7578,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2411 109),Z5338,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R u124 Z3308 124),Z6578,(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1099 24),(R (R Z4100 u12 12) u76 76),(R Z7847 u64 64),(R u24 Z1099 24)⟩,⟨(R u104 Z1861 104),(R Z4827 u8 8),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2551 113),Z5522,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3517,(R Z6799 u82 82),Z340⟩,⟨Z1317,Z4300,Z1317,Z1317⟩,⟨(R u109 Z2110 109),(R (R Z4946 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,Z5994,Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3762,(R Z7174 u82 82),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z4488,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,(R (R Z5025 u12 12) u76 76),Z2243,Z2243⟩,⟨(R u49 Z2902 49),Z6164,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3115 29) 45),Z6430,(R u65 Z27 65)⟩,⟨Z982,(R Z4034 u8 8),(R Z7696 u64 64),Z982⟩,⟨Z1759,(R (R (R Z4741 u8 8) u12 12) u76 76),Z1759,Z1759⟩,⟨(R u80 Z2471 80),Z5362,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨(R Z193 u76 76),Z3337,Z6636,(R Z193 u76 76)⟩,⟨(R u24 Z1152 24),Z4126,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1945 u40 40),(R Z4869 u8 8),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2602 113),Z5615,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3593,Z6839,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1360,Z4335,Z1360,Z1360⟩,⟨Z2159,(R (R Z4965 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2782,(R Z6025 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z696,Z3816,Z7285,Z696⟩,⟨(R (R u93 Z1499 93) u94 94),Z4540,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z5053 u12 12) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2975 124),Z6206,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3205,Z6514,(R u1 Z44 1)⟩,⟨Z999,(R (R Z4060 u12 12) u76 76),(R Z7740 u64 64),Z999⟩,⟨(R u103 Z1809 103),(R Z4774 u8 8),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2502 49),Z5425,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3390,(R Z6672 u64 64),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),Z4211,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z4909 u12 12) u76 76),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u124 Z2659 124),Z5768,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z480 u12 12),Z3642,(R Z6868 u64 64),(R Z480 u12 12)⟩,⟨Z1394,Z4381,Z1394,Z1394⟩,⟨Z2188,(R (R Z4984 u12 12) u76 76),Z2188,Z2188⟩,⟨(R u103 Z2819 103),Z6068,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3854,Z7390,(R u80 Z759 80)⟩,⟨(R u29 Z1564 29),Z4603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z5163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6250,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3263,Z6545,(R u1 Z101 1)⟩,⟨(R (R Z1037 u82 82) u88 88),(R (R Z4077 u12 12) u76 76),(R Z7781 u64 64),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u104 Z1845 104),(R Z4802 u8 8),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2520 113),Z5457,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z294,Z3462,Z6704,Z294⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4252,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z4927 u12 12) u76 76),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u49 Z2693 49),Z5954,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z525,Z3716,(R Z7030 u64 64),Z525⟩,⟨Z1418,Z4436,Z1418,Z1418⟩,⟨Z2223,(R (R Z5003 u12 12) u76 76),Z2223,Z2223⟩,⟨(R u24 Z2847 24),(R Z6116 u82 82),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3882,(R Z7522 u82 82),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1604,Z4668,Z1604,Z1604⟩,⟨(R u109 Z2359 109),Z5314,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3041,(R Z6292 u64 64),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3094 124),(R Z6396 u82 82),(R u1 Z12 1)⟩,⟨Z959,(R Z4000 u8 8),(R Z7587 u64 64),Z959⟩,⟨Z1727,Z4719,Z1727,Z1727⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5342,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3317,Z6586,(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1108 24),(R (R Z4105 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1868,(R Z4836 u8 8),Z1868,Z1868⟩,⟨(R Z2574 u82 82),Z5544,(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R u103 Z344 103),Z3547,Z6807,(R u103 Z344 103)⟩,⟨Z1327,Z4313,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z4951 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z6003,Z2769,Z2769⟩⟩,⟨⟨Z618,Z3767,Z7186,Z618⟩,⟨(R u29 Z1477 29),Z4498,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5037 u12 12) u76 76),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),Z6170,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3150 93) 109),Z6442,(R u65 Z31 65)⟩,⟨Z986,(R Z4044 u8 8),(R Z7717 u64 64),Z986⟩,⟨Z1763,(R (R (R Z4746 u8 8) u12 12) u76 76),Z1763,Z1763⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5377,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3352,Z6648,(R u65 Z226 65)⟩,⟨(R u24 Z1158 24),Z4155,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1951 104),(R Z4885 u8 8),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2612 113),Z5652,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3614,Z6846,(R u1 Z421 1)⟩,⟨Z1365,Z4347,Z1365,Z1365⟩,⟨Z2173,(R (R Z4969 u12 12) u76 76),Z2173,Z2173⟩,⟨Z2786,Z6030,Z2786,Z2786⟩⟩,⟨⟨Z715,Z3821,(R Z7317 u82 82),Z715⟩,⟨(R u29 Z1504 29),Z4552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z5069,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2983 124),Z6214,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3209 u94 94),Z6522,(R u65 Z65 65)⟩,⟨Z1003,(R (R Z4064 u12 12) u76 76),Z7751,Z1003⟩,⟨Z1818,(R Z4784 u8 8),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z5433,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3422,Z6680,Z276⟩,⟨Z1200,Z4219,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z4914 u12 12) u76 76),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u124 Z2665 124),Z5775,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z495,Z3649,(R Z6880 u64 64),Z495⟩,⟨Z1402,Z4387,Z1402,Z1402⟩,⟨Z2198,(R (R Z4989 u12 12) u76 76),Z2198,Z2198⟩,⟨(R u103 Z2823 103),Z6080,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z807 80),Z3861,(R Z7490 u82 82),(R u80 Z807 80)⟩,⟨(R u29 Z1568 29),Z4615,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),Z5198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3023 u60 60),Z6258,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3294,Z6552,(R u65 Z115 65)⟩,⟨(R (R Z1041 u82 82) u88 88),(R (R Z4082 u12 12) u76 76),(R Z7793 u64 64),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u104 Z1849 104),(R Z4807 u8 8),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2524 49),Z5467,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3488,(R Z6712 u64 64),Z298⟩,⟨(R u29 Z1255 29),Z4259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z4932 u12 12) u76 76),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u113 Z2720 113),Z5962,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3724,(R Z7086 u82 82),(R Z535 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),Z4447,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2230,(R (R Z5008 u12 12) u76 76),Z2230,Z2230⟩,⟨Z2868,Z6130,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3946,(R Z7532 u82 82),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4676,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z5320,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,(R Z6360 u82 82),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3098 124),Z6408,(R u65 Z19 65)⟩,⟨Z968,(R Z4012 u8 8),Z7612,Z968⟩,⟨Z1735,(R (R (R Z4733 u8 8) u12 12) u76 76),Z1735,Z1735⟩,⟨(R (R Z2456 u40 40) u64 64),Z5350,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z179,Z3321,Z6594,Z179⟩,⟨(R (R (R Z1142 u82 82) u88 88) u94 94),(R (R Z4114 u12 12) u76 76),(R (R (R Z1142 u82 82) u88 88) u94 94),(R (R (R Z1142 u82 82) u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z4842 u8 8),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),Z5557,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z3572,(R Z6817 u64 64),Z380⟩,⟨Z1337,Z4318,Z1337,Z1337⟩,⟨Z2147,(R (R Z4955 u12 12) u76 76),Z2147,Z2147⟩,⟨Z2774,Z6010,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3794,Z7224,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z4516,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2270,(R (R Z5042 u12 12) u76 76),Z2270,Z2270⟩,⟨Z2952,Z6182,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3176,Z6494,(R u1 Z36 1)⟩,⟨Z991,(R (R Z4051 u12 12) u76 76),(R Z7729 u64 64),Z991⟩,⟨(R Z1787 u39 39),(R Z4753 u8 8),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2491 49),Z5386,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3359,Z6654,Z247⟩,⟨Z1165,Z4176,Z1165,Z1165⟩,⟨(R u104 Z1962 104),(R Z4896 u8 8),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2617 113),Z5711,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3619,Z6851,(R u65 Z441 65)⟩,⟨Z1376,Z4354,Z1376,Z1376⟩,⟨Z2178,(R (R Z4974 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2796,(R Z6048 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z742,Z3829,Z7323,Z742⟩,⟨(R u29 Z1508 29),Z4576,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z5093,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2987 124),Z6226,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3234 u64 64),(R Z6530 u64 64),(R Z87 u82 82)⟩,⟨(R u24 Z1007 24),(R (R Z4068 u12 12) u76 76),Z7761,(R u24 Z1007 24)⟩,⟨Z1826,(R Z4788 u8 8),Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z5439,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3430,Z6684,Z285⟩,⟨(R u24 Z1206 24),Z4238,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2015 103),(R (R Z4919 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2670,Z5809,Z2670,Z2670⟩⟩,⟨⟨Z505,Z3668,(R Z6931 u64 64),Z505⟩,⟨Z1408,Z4404,Z1408,Z1408⟩,⟨Z2209,(R (R Z4993 u12 12) u76 76),Z2209,Z2209⟩,⟨(R u103 Z2830 103),Z6090,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z817 80),Z3874,(R Z7498 u82 82),(R u80 Z817 80)⟩,⟨(R u93 Z1582 93),Z4620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),Z5218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3030 124),Z6272,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3299,Z6560,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R Z4086 u12 12) u76 76),Z7825,(R u93 Z1070 93)⟩,⟨Z1853,(R Z4813 u8 8),Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z5477,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z317,Z3495,Z6738,Z317⟩,⟨(R u93 Z1286 93),Z4266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2069 104),(R (R Z4937 u12 12) u76 76),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2742,(R Z5974 u82 82),Z2742,Z2742⟩⟩,⟨⟨Z551,Z3733,(R Z7127 u64 64),Z551⟩,⟨Z1444,Z4464,Z1444,Z1444⟩,⟨Z2235,(R (R Z5014 u12 12) u76 76),Z2235,Z2235⟩,⟨(R u104 Z2874 104),Z6142,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z3976 u8 8) u12 12) u76 76),(R Z7546 u82 82),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u94 94),Z4688,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2382,Z5325,Z2382,Z2382⟩,⟨(R u124 Z3082 124),(R Z6368 u82 82),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3102 124),Z6422,(R u65 Z23 65)⟩,⟨Z972,(R Z4023 u8 8),(R Z7629 u64 64),Z972⟩,⟨Z1754,(R (R (R Z4737 u8 8) u12 12) u76 76),Z1754,Z1754⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5357,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z189 u76 76),Z3328,(R Z6600 u64 64),(R Z189 u76 76)⟩,⟨(R (R (R Z1147 u82 82) u88 88) u94 94),(R (R Z4118 u12 12) u76 76),(R (R (R Z1147 u82 82) u88 88) u94 94),(R (R (R Z1147 u82 82) u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z4855 u8 8),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2588 49),Z5608,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3582,Z6833,(R u104 Z386 104)⟩,⟨(R (R Z1355 u82 82) u94 94),Z4326,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2153,(R (R Z4960 u12 12) u76 76),Z2153,Z2153⟩,⟨Z2778,Z6018,Z2778,Z2778⟩⟩,⟨⟨Z671,Z3800,(R Z7247 u64 64),Z671⟩,⟨(R u93 Z1495 93),Z4531,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2280 124),(R (R Z5047 u12 12) u76 76),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z2969 u60 60),Z6194,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3182 u64 64),Z6506,(R u1 Z40 1)⟩,⟨(R u24 Z995 24),(R (R Z4055 u12 12) u76 76),Z7735,(R u24 Z995 24)⟩,⟨(R u103 Z1796 103),(R Z4766 u8 8),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2496 49),Z5418,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z266,Z3382,Z6662,Z266⟩,⟨Z1190,Z4190,Z1190,Z1190⟩,⟨Z1967,(R (R Z4905 u12 12) u76 76),Z1967,Z1967⟩,⟨Z2651,Z5723,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3635,Z6864,Z459⟩,⟨Z1382,Z4368,Z1382,Z1382⟩,⟨Z2184,(R (R Z4979 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2815,Z6060,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z755 80),Z3847,(R Z7361 u64 64),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),Z4596,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z5123,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2991,(R Z6238 u82 82),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3258,Z6536,(R u1 Z91 1)⟩,⟨Z1024,(R (R Z4073 u12 12) u76 76),Z7776,Z1024⟩,⟨Z1833,(R Z4794 u8 8),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z5448,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3455,Z6694,Z290⟩,⟨(R u24 Z1214 24),Z4247,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2029 103),(R (R Z4923 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2674 124),Z5871,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3675,Z6996,(R Z509 u76 76)⟩,⟨Z1412,Z4416,Z1412,Z1412⟩,⟨Z2217,(R (R Z4998 u12 12) u76 76),Z2217,Z2217⟩,⟨Z2835,(R Z6100 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3878,(R Z7516 u82 82),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1592 93),Z4656,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),Z5308,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3034 124),Z6284,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3303 124),(R Z6567 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R Z4095 u12 12) u76 76),(R Z7832 u64 64),(R u93 Z1083 93)⟩,⟨(R u104 Z1857 104),(R Z4817 u8 8),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2532 49),Z5512,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3501,Z6766,(R Z326 u39 39)⟩,⟨Z1304,Z4288,Z1304,Z1304⟩,⟨(R u104 Z2082 104),(R (R Z4941 u12 12) u76 76),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2749,Z5986,Z2749,Z2749⟩⟩,⟨⟨Z557,Z3758,(R Z7157 u64 64),Z557⟩,⟨(R u124 Z1452 124),Z4474,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2239,(R (R Z5020 u12 12) u76 76),Z2239,Z2239⟩,⟨(R u104 Z2883 104),Z6150,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z905,(R Z3986 u8 8),(R Z7559 u82 82),Z905⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4696,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z5329,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3086 124),(R Z6380 u82 82),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41223 ok41223)
