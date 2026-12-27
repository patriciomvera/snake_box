import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s24205 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139651668533374) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 139653010784382) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 8559955857719852957704) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108019664322756792) (lf 8707836071577133973542) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 684626317392527492) (lf 1144030863249358864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1071961176664260774) (lf 137998239137806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 8560226073697495678984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326247) (lf 8707908145663846449220) (lf 3326247) (lf 3326247))) (node (node (lf 10035244958226898321416) (lf 13691486280) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953526453) (lf 16846258284) (lf 12953526453) (lf 12953526453)) (node (lf 7852630117) (lf 135249997512726) (lf 7852630117) (lf 7852630117)) (lf 3375485)) (node (node (lf 13745439023113) (lf 123156845625388) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601584) (lf 1130517868027969592) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040927441) (lf 118761215164496) (lf 16040927441) (lf 16040927441)) (lf 139648916750462))) (node (node (node (lf 7158066364012550996100) (lf 918817896531165200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 828747552714588168) (lf 3288637449) (lf 3288637449)) (node (lf 1504262754050555918) (lf 118756383326216) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9445881521099734106302) (lf 1044942872669356080) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 95117487743115) (lf 7084324427007554584600) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187603) (lf 137998641790996) (lf 3557187603) (lf 3557187603)) (node (lf 15101272217) (lf 78074720927756) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 8707908152260916215888) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 7895981169550786134046) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 972867689868099620) (lf 1548443) (lf 1548443)) (node (lf 7986815079) (lf 9445705825730765193238) (lf 7986815079) (lf 7986815079)) (lf 783715955024183312)) (node (node (lf 101715094462601) (lf 112161863565358) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 1130534361507938372) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 140753863966836) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783720904101576748))) (node (node (node (lf 13221601413) (lf 1008893187613507600) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1130538755527983112) (lf 15772000427) (lf 15772000427)) (node (lf 8929188018558074372242) (lf 7969741112153366380552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248821441) (lf 1153049056546455600) (lf 17248821441) (lf 17248821441))) (node (node (lf 7527046286980976582794) (lf 116558433681432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 137998776008726) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038111) (lf 738668407435853838) (lf 14967038111) (lf 14967038111)) (lf 3359063)) (node (node (lf 99516071190661) (lf 954868684722536478) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074925) (lf 1130522264866586662) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 135251071254566) (lf 1908841) (lf 1908841)) (lf 85772108062744)) (node (node (lf 103914386137229) (lf 1144013269854912564) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 972891879123910736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880279) (lf 7969822192339821985828) (lf 16577880279) (lf 16577880279)) (lf 116560313475124))) (node (node (node (lf 10134610055) (lf 810727102596153360) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 936833944040112140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 7305793433487435923464) (lf 65426915254295) (lf 65426915254295)) (node (lf 3457297) (lf 7969885260326791331908) (lf 3457297) (lf 3457297))) (node (node (lf 96217938911367) (lf 94568469561388) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416508055) (lf 16845684774) (lf 12416508055) (lf 12416508055)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 3260781)) (node (node (lf 10268893331) (lf 7084333445201925619756) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 127553751547952) (lf 8523341855) (lf 8523341855)) (node (lf 15906480301) (lf 140749837434936) (lf 15906480301) (lf 15906480301)) (lf 86871888125982)) (node (node (lf 319523) (lf 1144037463540351040) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 1130537662458789992) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798361) (lf 9445831934216913190948) (lf 16577798361) (lf 16577798361)) (lf 1144019869408149568)))) (node (node (node (node (lf 1204357) (lf 15034122435) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 698134917183275016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 7231799291609604079624) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056435) (lf 9445777892120896274470) (lf 2056435) (lf 2056435))) (node (node (lf 83572548509828) (lf 774704908015599640) (lf 83572548509828) (lf 83572548509828)) (node (lf 8781505959233624260750) (lf 1130512367651176462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106505241) (lf 9076734907762302648328) (lf 48934106505241) (lf 48934106505241)) (node (lf 3506479) (lf 8781587036667273412678) (lf 3506479) (lf 3506479))) (node (node (lf 79724190736521) (lf 139648446742600) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581241) (lf 16510050422) (lf 1581241) (lf 1581241)) (node (lf 6778560549) (lf 7969732112650693017622) (lf 6778560549) (lf 6778560549)) (lf 3359103)) (node (node (lf 48929945346057) (lf 1144026467081895980) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624304824) (lf 1130534360702631992) (lf 106115624304824) (lf 106115624304824)) (node (lf 17248886993) (lf 140751448047696) (lf 17248886993) (lf 17248886993)) (lf 864780749256523806))) (node (node (node (lf 1409392645) (lf 85771571232784) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 891797947497889800) (lf 7046733833) (lf 7046733833)) (node (lf 184723389874192) (lf 140746616209416) (lf 184723389874192) (lf 184723389874192)) (node (lf 2105473) (lf 1044943972181000240) (lf 2105473) (lf 2105473))) (node (node (lf 86321394720901) (lf 9371720692151699734552) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466515) (lf 936833944576983060) (lf 1466515) (lf 1466515)) (node (lf 2056415) (lf 972854491231944716) (lf 2056415) (lf 2056415)) (lf 3260741)) (node (node (lf 7748434236364146507923) (lf 783713201413275678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 1071946881670430756) (lf 1564827) (lf 1564827)) (node (lf 7986798663) (lf 108862657576996) (lf 7986798663) (lf 7986798663)) (lf 79169669586960)) (node (node (lf 119307280490633) (lf 123159530815534) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940559313576148996) (lf 1130517868967493702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1675403390463279156) (lf 7969741127546529169444) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 112161730093100))) (node (node (node (lf 1105927) (lf 774698305577123856) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1130481581190922252) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 828737101985349640) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 1140973579) (lf 123158993764376) (lf 1140973579) (lf 1140973579)) (node (lf 103915996881045) (lf 1130512368188047382) (lf 103915996881045) (lf 103915996881045)) (node (lf 141302345490649) (lf 7969741115451901263886) (lf 141302345490649) (lf 141302345490649)) (lf 3211609)) (node (node (lf 117108525670533) (lf 963857187447832606) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559213) (lf 1071947981182058534) (lf 12953559213) (lf 12953559213)) (node (lf 1925227) (lf 13288128560) (lf 1925227) (lf 1925227)) (lf 89620398800920)) (node (node (lf 846763051944411276) (lf 1144037462735044660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 1071971070926241872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2089207) (lf 8560172045895129923620) (lf 2089207) (lf 2089207)) (lf 105564055601216))) (node (node (node (lf 13355901063) (lf 9371756716550672252944) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1130533258238197772) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 8707745983091911983112) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326229) (lf 9076689904751377694788) (lf 3326229) (lf 3326229))) (node (node (lf 783713206245908618) (lf 123156846313516) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577257623) (lf 16845832248) (lf 16577257623) (lf 16577257623)) (node (lf 1925351) (lf 7674674278363839266836) (lf 1925351) (lf 1925351)) (lf 3178869)) (node (node (lf 118208171548823) (lf 9371729710346070769708) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114341567) (lf 130852286480432) (lf 17114341567) (lf 17114341567)) (node (lf 8523735143) (lf 127556503011396) (lf 8523735143) (lf 8523735143)) (lf 107215269888064)) (node (node (lf 1466531) (lf 139651667968072) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 1099009161364930670) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248985305) (lf 972868784883105830) (lf 17248985305) (lf 17248985305)) (lf 14228676680)))) (node (node (node (node (lf 1204359) (lf 123159665205334) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 10402988040) (lf 7046750245) (lf 7046750245)) (node (lf 1062963875027697804) (lf 8707538817509052563464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1711438234930479164) (lf 891813885987192880) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 11476787339) (lf 963856092365504536) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 1044920335231418382) (lf 4362477615) (lf 4362477615)) (node (lf 14564384981) (lf 9445705818034183798792) (lf 14564384981) (lf 14564384981)) (node (lf 3473723) (lf 8560262136579375169606) (lf 3473723) (lf 3473723))) (node (node (lf 79724123619464) (lf 15034122396) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416622745) (lf 747687708499165220) (lf 12416622745) (lf 12416622745)) (node (lf 15638241445) (lf 1153003976569258006) (lf 15638241445) (lf 15638241445)) (lf 3539327)) (node (node (lf 48932092846101) (lf 1144037462198173740) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922744) (lf 936856485035114564) (lf 140750441922744) (lf 140750441922744)) (node (lf 140753462198480) (lf 140751984918616) (lf 140753462198480) (lf 140753462198480)) (lf 116559172583454))) (node (node (node (lf 4630683653) (lf 6346391609265000529936) (lf 4630683653) (lf 4630683653)) (node (lf 7046897673) (lf 1130522262853320712) (lf 7046897673) (lf 7046897673)) (node (lf 15101206673) (lf 7305649318299359805448) (lf 15101206673) (lf 15101206673)) (node (lf 17249067233) (lf 1153035862406725680) (lf 17249067233) (lf 17249067233))) (node (node (lf 112710479126669) (lf 9371729699350954491928) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 1130534358286712852) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 9529851918) (lf 1728667) (lf 1728667)) (lf 3211591)) (node (node (lf 86321931657363) (lf 1008901984646184990) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056371) (lf 137999849750566) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863)) (lf 112163273441296)) (node (node (lf 972878684850667668) (lf 1144037462332391470) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111747289221) (lf 1130531063107223622) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547829) (lf 9445480653445977653284) (lf 16443547829) (lf 16443547829)) (lf 123156845584428))) (node (node (node (lf 4764803079) (lf 1008900884195016720) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 1130493675819008012) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098997070630109380) (lf 972852292208689160) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3482023) (lf 9445615772429915291704) (lf 3482023) (lf 3482023))) (node (node (lf 3154255887) (lf 9371909843336049639448) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 1044920335768289302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709958062288) (lf 7969885230639977381902) (lf 123709958062288) (lf 123709958062288)) (lf 3162467)) (node (node (lf 7822230220957885309074) (lf 963882481047224350) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12684992669) (lf 138001057775664) (lf 12684992669) (lf 12684992669)) (node (lf 9224444023324234301610) (lf 16509747248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 116559172534296)) (node (node (lf 157234323775502) (lf 123158187802688) (lf 157234323775502) (lf 157234323775502)) (node (lf 57729259987013) (lf 1153059507275825232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880279) (lf 9445624768634053771300) (lf 16577880279) (lf 16577880279)) (lf 112163273834560))) (node (node (node (lf 1677860873) (lf 112159850299408) (lf 1677860873) (lf 1677860873)) (node (lf 61026049777679) (lf 698140415144149006) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 7674737322161552801800) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490073) (lf 8707800059272789360708) (lf 3490073) (lf 3490073))) (node (node (lf 9346855575561) (lf 963865988238589998) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675349635222) (lf 16845946950) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1990891) (lf 8560226080294565445652) (lf 1990891) (lf 1990891)) (lf 3342709)) (node (node (lf 118208171532435) (lf 1008905284120641580) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 135250333057072) (lf 12819226783) (lf 12819226783)) (node (lf 17114718439) (lf 114362497499206) (lf 17114718439) (lf 17114718439)) (lf 13691486275)) (node (node (lf 99517413499013) (lf 123159664312392) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 639585917098639368) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443449529) (lf 9445561719338782097446) (lf 16443449529) (lf 16443449529)) (lf 139651063988296)))) (node (node (node (node (lf 1335435) (lf 139653010145347) (lf 1335435) (lf 1335435)) (node (lf 3825524745) (lf 747682759421771784) (lf 3825524745) (lf 3825524745)) (node (lf 5436399631) (lf 101164197019656) (lf 5436399631) (lf 5436399631)) (node (lf 1720445434923499582) (lf 1153022668266995760) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 24740152582155) (lf 918821195602968600) (lf 24740152582155) (lf 24740152582155)) (node (lf 3288702993) (lf 1130534357884059662) (lf 3288702993) (lf 3288702993)) (node (lf 14564384921) (lf 9003074032256896827400) (lf 14564384921) (lf 14564384921)) (node (lf 3440961) (lf 9445777909713082318918) (lf 3440961) (lf 3440961))) (node (node (lf 114358941237384) (lf 6641602572536254922782) (lf 114358941237384) (lf 114358941237384)) (node (lf 1414164371881738282) (lf 1130504672546062372) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443547845) (lf 7674728322658879438870) (lf 16443547845) (lf 16443547845)) (lf 89620667826192)) (node (node (lf 10330573028832560971784) (lf 918839888777314350) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1044942876092203076) (lf 581699) (lf 581699)) (node (lf 7986913395) (lf 140753327095916) (lf 7986913395) (lf 7986913395)) (lf 123155906060318))) (node (node (node (lf 11074084997) (lf 711647910793822224) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 1071941932593037320) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 9002749773083725561864) (lf 14295916691) (lf 14295916691)) (node (lf 141304358772929) (lf 1108004263508508720) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 112711552835717) (lf 7896071238244798824472) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 738675561106538518) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101321431) (lf 114358739402766) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 117108525670547) (lf 954862087652671518) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 891803996086911014) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959)) (lf 123154966536208)) (node (node (lf 1286299) (lf 9371810779537410097204) (lf 1286299) (lf 1286299)) (node (lf 1026937276495052932) (lf 1098987171132375110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13798732086116386390102) (lf 1044925280483147812) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 123156980588590))) (node (node (node (lf 9597689991) (lf 954858788178214928) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 137998104920076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098997070629994644) (lf 7305739390291907379208) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211529) (lf 7969930289725995352120) (lf 3211529) (lf 3211529))) (node (node (lf 87420906365063) (lf 116558837022750) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 1130538756467507222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 876647) (lf 101165002326036) (lf 876647) (lf 876647)) (lf 3178857)) (node (node (lf 1237015) (lf 1008923974879068190) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 114359611818032) (lf 4362592287) (lf 4362592287)) (node (lf 15906726093) (lf 114361557975096) (lf 15906726093) (lf 15906726093)) (lf 123158389784600)) (node (node (lf 999903581552459926) (lf 123158994092096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 1153059507812696152) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896665) (lf 9076770951952484466724) (lf 16577896665) (lf 16577896665)) (lf 963877535526600768))) (node (node (node (lf 79791760533807327459983364) (lf 963882480107700240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 738675560569667598) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976533143) (lf 9002902895471056437256) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473695) (lf 9445669822222513602628) (lf 3473695) (lf 3473695))) (node (node (lf 44533509398543) (lf 105563585839168) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543157) (lf 16846094424) (lf 4362543157) (lf 4362543157)) (node (lf 8929278100447367282850) (lf 108861718052886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342711)) (node (node (lf 14429708439) (lf 1008911881190506540) (lf 14429708439) (lf 14429708439)) (node (lf 70922862534705) (lf 1130511270958104632) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040960233) (lf 130855172161606) (lf 16040960233) (lf 16040960233)) (lf 117658213859395)) (node (node (lf 1026919682631049378) (lf 15034122444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 81372987424776) (lf 13758980235) (lf 13758980235)) (node (lf 15638143161) (lf 9445624769733565399078) (lf 15638143161) (lf 15638143161)) (lf 15034056867))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117661971955779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 123159665344598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 8707529810309797806088) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153056760108089528) (lf 8781623047872106397734) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 79174032212100) (lf 1008923973939544080) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071952929991475342) (lf 828747553117241358) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 8707800026287440527368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457321) (lf 7969930297422576746566) (lf 3457321) (lf 3457321))) (node (node (lf 10035389073414974177288) (lf 14228357192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416622745) (lf 15973179502) (lf 12416622745) (lf 12416622745)) (node (lf 7315693637) (lf 140747555733526) (lf 7315693637) (lf 7315693637)) (lf 3391869)) (node (node (lf 31337759301653) (lf 116561924161580) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568816) (lf 1130522266074546232) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248936145) (lf 127557308317776) (lf 17248936145) (lf 17248936145)) (lf 139648446742595))) (node (node (node (lf 872488965) (lf 1008889889078575120) (lf 872488965) (lf 872488965)) (node (lf 7046832165) (lf 1130504670667014152) (lf 7046832165) (lf 7046832165)) (node (lf 183625824387086) (lf 127552476479496) (lf 183625824387086) (lf 183625824387086)) (node (lf 9445881521099733975230) (lf 1153029265336860720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 112709673787531) (lf 774702703623634968) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482931) (lf 1130504671472320532) (lf 1482931) (lf 1482931)) (node (lf 1008925627905638552) (lf 9395634188) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178821) (lf 9445777915210640457808) (lf 3178821) (lf 3178821))) (node (node (lf 12013707411) (lf 1008900885134540830) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 1044925283906158628) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 91270471270436) (lf 7047274567) (lf 7047274567)) (lf 810737552788455440)) (node (node (lf 119307280507017) (lf 123156979843118) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 1130537660042870852) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 140753998184566) (lf 2007157) (lf 2007157)) (lf 878297596391964716))) (node (node (node (lf 11074183301) (lf 6420241635954756255760) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1153006725885853704) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530437) (lf 8560036922513145774088) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 1153052355081388080) (lf 3187075) (lf 3187075))) (node (node (lf 7527046286980775231620) (lf 123155503448088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 1130504671606538262) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114587295) (lf 7305649321597894688782) (lf 17114587295) (lf 17114587295)) (lf 3424599)) (node (node (lf 117108257235077) (lf 7896071241543333707806) (lf 117108257235077) (lf 117108257235077)) (node (lf 499765) (lf 1044926383417786406) (lf 499765) (lf 499765)) (node (lf 1621353597059760200) (lf 140748629475366) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 878288798956634136)) (node (node (lf 86321998758028) (lf 123158993993780) (lf 86321998758028) (lf 86321998758028)) (node (lf 126458200121538) (lf 1130522267685158992) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023667) (lf 8560118002699601379364) (lf 2023667) (lf 2023667)) (lf 963869287243235380))) (node (node (node (lf 11208351879) (lf 918833289694183440) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 1044920335097200652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490065) (lf 8560181070686570725444) (lf 3490065) (lf 3490065))) (node (node (lf 6420178585566483398790) (lf 112161730035756) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405095) (lf 1269808) (lf 16577405095) (lf 16577405095)) (node (lf 1990885) (lf 135249863294996) (lf 1990885) (lf 1990885)) (lf 3309933)) (node (node (lf 118207768879251) (lf 918829993038299180) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581247) (lf 138004279394352) (lf 1581247) (lf 1581247)) (node (lf 1067481769849749676) (lf 108864805060676) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 94568940011564)) (node (node (lf 1351843) (lf 14228750408) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1130538761970434152) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798329) (lf 828753594659766310) (lf 16577798329) (lf 16577798329)) (lf 13690798147)))) (node (node (node (node (lf 1335429) (lf 139652204838979) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 1130481580922486792) (lf 3288653861) (lf 3288653861)) (node (lf 130305886822541) (lf 7305586267904576503816) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 9445804913718660546598) (lf 2056427) (lf 2056427))) (node (node (lf 1006739467) (lf 864776900563173400) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 936833944174329870) (lf 3288719405) (lf 3288719405)) (node (lf 1549287205854838808) (lf 9445669789237164769288) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3391797) (lf 9002947965552190685254) (lf 3391797) (lf 3391797))) (node (node (lf 114908697059469) (lf 14228750492) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515673) (lf 16846340214) (lf 1515673) (lf 1515673)) (node (lf 15906709733) (lf 8560027923010472411158) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 48932092846103) (lf 123159530799148) (lf 48932092846103) (lf 48932092846103)) (node (lf 1153027620231151800) (lf 1130537659237564472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153052362330144976) (lf 127557845188696) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 878307491057238046))) (node (node (node (lf 2483134469) (lf 112160656195600) (lf 2483134469) (lf 2483134469)) (node (lf 3825606665) (lf 1130512367248523272) (lf 3825606665) (lf 3825606665)) (node (lf 15101206733) (lf 6125057697579801018376) (lf 15101206733) (lf 15101206733)) (node (lf 8658083905) (lf 1153030364848504880) (lf 8658083905) (lf 8658083905))) (node (node (lf 95117487743109) (lf 783709902878392344) (lf 95117487743109) (lf 95117487743109)) (node (lf 1990835) (lf 1130522263658627092) (lf 1990835) (lf 1990835)) (node (lf 1826971) (lf 8707836057283482812428) (lf 1826971) (lf 1826971)) (lf 3293509)) (node (node (lf 1220629) (lf 918829992098775070) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 1130537657895387172) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663)) (lf 107212047974416)) (node (node (lf 119309428007049) (lf 1144030865262624814) (lf 119309428007049) (lf 119309428007049)) (node (lf 11953940559313576148996) (lf 972886381565771846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443662549) (lf 8560036937906308562980) (lf 16443662549) (lf 16443662549)) (lf 112163273670700))) (node (node (node (lf 1006706695) (lf 918828891647606800) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 698139315498287116) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704738771141) (lf 882780298319101960) (lf 134704738771141) (lf 134704738771141)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163))) (node (node (lf 1140973575) (lf 1144026465739718680) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 936833944711200790) (lf 134702859460757) (lf 134702859460757)) (node (lf 141302345490641) (lf 9445480641351349747726) (lf 141302345490641) (lf 141302345490641)) (lf 3277145)) (node (node (lf 117110136348821) (lf 123155906101278) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559197) (lf 1130534359494672422) (lf 12953559197) (lf 12953559197)) (node (lf 7449976939) (lf 13959299120) (lf 7449976939) (lf 7449976939)) (lf 107212584845336)) (node (node (lf 1302559) (lf 112163071524928) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 1130534362313244752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781975) (lf 9445615761434799013924) (lf 16577781975) (lf 16577781975)) (lf 107215269199936))) (node (node (node (lf 13356032135) (lf 918839886764048400) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 1071941932861472780) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 9002893888271801679880) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 9445624786226239815748) (lf 3162391) (lf 3162391))) (node (node (lf 783713206245908614) (lf 1144008873822109740) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 855785096216887446) (lf 13154607172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1990887) (lf 7674737328758622568468) (lf 1990887) (lf 1990887)) (lf 3195253)) (node (node (lf 10268893319) (lf 7084360466799689891884) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 138004682096688) (lf 1564847) (lf 1564847)) (node (lf 8523735087) (lf 129755526299716) (lf 8523735087) (lf 8523735087)) (lf 10940022856)) (node (node (lf 1351717) (lf 117661971955784) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 76974940848136) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248985273) (lf 1044926379994775590) (lf 17248985273) (lf 17248985273)) (lf 15032975427)))) (node (node (node (node (lf 1335431) (lf 1144031961552699459) (lf 1335431) (lf 1335431)) (node (lf 3825606695) (lf 16845438984) (lf 3825606695) (lf 3825606695)) (node (lf 1062962225558880396) (lf 90169080578056) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089087) (lf 936849882931986480) (lf 2089087) (lf 2089087))) (node (node (lf 13624270987) (lf 123155772538904) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 1130531059349127182) (lf 3288719377) (lf 3288719377)) (node (lf 119311441764505) (lf 8707908112678497615880) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935))) (node (node (lf 936828446616682632) (lf 123159664885846) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526425) (lf 90170355744804) (lf 12953526425) (lf 12953526425)) (node (lf 16443613413) (lf 7305739397988488773654) (lf 16443613413) (lf 16443613413)) (lf 3178881)) (node (node (lf 48932092846089) (lf 7084360467899201519662) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441906360) (lf 1130517868833275972) (lf 140750441906360) (lf 140750441906360)) (node (lf 140753462165712) (lf 129757942218856) (lf 140753462165712) (lf 140753462165712)) (lf 116558836293662))) (node (node (node (lf 4630814725) (lf 6420178585559972954128) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606016802824) (lf 1044920334828765192) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 123159329734800) (lf 7969732104954111623176) (lf 123159329734800) (lf 123159329734800)) (node (lf 17249067201) (lf 1044953867785797680) (lf 17249067201) (lf 17249067201))) (node (node (lf 112711552868493) (lf 1008905282778464280) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 1130537656821645332) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395)) (lf 3260743)) (node (node (lf 99516071190675) (lf 9371729702649489375262) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 828753601303609382) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 116559172468752)) (node (node (lf 7969822186296669536392) (lf 918839889179967540) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1026937276964839618) (lf 1130533262130511942) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443416757) (lf 828752495148138532) (lf 16443416757) (lf 16443416757)) (lf 1144008874291871788))) (node (node (node (lf 1543626759) (lf 6641611572038928285712) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 747682759690207244) (lf 59926672416781) (lf 59926672416781)) (node (lf 972894631594852500) (lf 1044909887320358920) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3514795) (lf 7674737348549831868472) (lf 3514795) (lf 3514795))) (node (node (lf 3154370575) (lf 1144037460855996440) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 1130531059885998102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140752589668568) (lf 82473304375316) (lf 140752589668568) (lf 140752589668568)) (lf 3195235)) (node (node (lf 7822230218758660702340) (lf 123158993813534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864795044384964764) (lf 138001863180336) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1941613) (lf 17180917808) (lf 1941613) (lf 1941613)) (lf 116558433640472)) (node (node (lf 1288063580368977934) (lf 1144019866924679232) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 40136939708425) (lf 1130531064315183192) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783959) (lf 8560262117887677497380) (lf 17114783959) (lf 17114783959)) (lf 116561118781504))) (node (node (node (lf 40133852274697) (lf 116557896810512) (lf 40133852274697) (lf 40133852274697)) (node (lf 91276186993368266130636814) (lf 1130485979371716622) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 118211661586583) (lf 7969885227341442498568) (lf 118211661586583) (lf 118211661586583)) (node (lf 3359007) (lf 8781587035567761784900) (lf 3359007) (lf 3359007))) (node (node (lf 26939175854093) (lf 123156980531246) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287171734) (lf 13959913552) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1925315) (lf 9445705824631253565460) (lf 1925315) (lf 1925315)) (lf 3162487)) (node (node (lf 14429642899) (lf 918839888643096620) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 140747891277872) (lf 17114325167) (lf 17114325167)) (node (lf 16040911023) (lf 118760544075846) (lf 16040911023) (lf 16040911023)) (lf 13691805852)) (node (node (lf 125906229502117) (lf 1144031961552699464) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 7674485120582419595272) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248887001) (lf 7969876236634862157862) (lf 17248887001) (lf 17248887001)) (lf 14228750499)))) (node (node (node (node (lf 1597579) (lf 139653010710654) (lf 1597579) (lf 1597579)) (node (lf 7046897703) (lf 1130494775062216712) (lf 7046897703) (lf 7046897703)) (node (lf 7449747471) (lf 107761266884616) (lf 7449747471) (lf 7449747471)) (node (lf 1720445434923434046) (lf 891820483057057840) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 24740152582149) (lf 954849992621932568) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416605713) (lf 1130538755930636302) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 9445795890026731372552) (lf 15101272277) (lf 15101272277)) (node (lf 3473729) (lf 8560262142076933308496) (lf 3473729) (lf 3473729))) (node (node (lf 114358941221000) (lf 7084324430306089467934) (lf 114358941221000) (lf 114358941221000)) (node (lf 1564861) (lf 882795697320525860) (lf 1564861) (lf 1564861)) (node (lf 16443547813) (lf 7674737329858134196246) (lf 16443547813) (lf 16443547813)) (lf 734173610343907344)) (node (node (lf 84122774184073) (lf 7896071250339426730030) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1130531062973005892) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 135255903092846) (lf 7986896947) (lf 7986896947)) (lf 123158389833758))) (node (node (node (lf 13221568645) (lf 918821195066097680) (lf 13221568645) (lf 13221568645)) (node (lf 3020251147) (lf 1130534357481406472) (lf 3020251147) (lf 3020251147)) (node (lf 16309215443) (lf 9445471630853560107016) (lf 16309215443) (lf 16309215443)) (node (lf 2105569) (lf 1153040260453302320) (lf 2105569) (lf 2105569))) (node (node (lf 112711552966797) (lf 1008911879848329240) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 747682760361295894) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 17114603743) (lf 130851414065166) (lf 17114603743) (lf 17114603743)) (lf 3359055)) (node (node (lf 86321931657349) (lf 1008905283181117470) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575925) (lf 1130512369261789222) (lf 4362575925) (lf 4362575925)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927)) (lf 123158389719056)) (node (node (lf 1302683) (lf 116560312729652) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 1130537660177088582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1684415537856004198) (lf 1098968476816900132) (lf 1684415537856004198) (lf 1684415537856004198)) (lf 123156979802158))) (node (node (node (lf 10134560903) (lf 7895990169053459496976) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 828747552983023628) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 8560226100085774745656) (lf 3326217) (lf 3326217))) (node (node (lf 96216999387271) (lf 963857192145567774) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416606375) (lf 11007123492) (lf 12416606375) (lf 12416606375)) (node (lf 942183) (lf 108861583835156) (lf 942183) (lf 942183)) (lf 3211625)) (node (node (lf 47830836387863) (lf 9371909846634584522782) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523358271) (lf 138002668585008) (lf 8523358271) (lf 8523358271)) (node (lf 15906726061) (lf 118759604551736) (lf 15906726061) (lf 15906726061)) (lf 1143997876692082712)) (node (node (lf 999903581552459918) (lf 123159530963008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745223) (lf 1130533264412213352) (lf 57730333745223) (lf 57730333745223)) (node (lf 17249001705) (lf 9445705833427346587684) (lf 17249001705) (lf 17249001705)) (lf 123158188548160))) (node (node (node (lf 84122371432583) (lf 123158993698832) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 747682759824424974) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 9076689871766028861448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490079) (lf 8560262135479863541828) (lf 3490079) (lf 3490079))) (node (node (lf 26939175837705) (lf 116561118724160) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953542169) (lf 15570526312) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315726437) (lf 114359276273686) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 14429642887) (lf 9371810775139363586092) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568176) (lf 891813891691561016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17248936173) (lf 134153707094086) (lf 17248936173) (lf 17248936173)) (lf 15033720988)) (node (node (lf 1026915284114751620) (lf 139652205478014) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 7231790284410349322248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1153056760913527000) (lf 7969930279830390702118) (lf 1153056760913527000) (lf 1153056760913527000)) (lf 15034056771))))) (node (node (node (node (node (lf 1106053) (lf 117661972848726) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 139653010849918) (lf 11745419399) (lf 11745419399)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153055660596461752) (lf 9445705834526858215462) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 83572078723204) (lf 9371909838938003128336) (lf 83572078723204) (lf 83572078723204)) (node (lf 1071961176664260750) (lf 1130504671069667342) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 8781587002582412951560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391789) (lf 8560226107782356140102) (lf 3391789) (lf 3391789))) (node (node (lf 10035389090457605750792) (lf 117658213859400) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1515701) (lf 16846274670) (lf 1515701) (lf 1515701)) (node (lf 7852564549) (lf 6125057705276382412822) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 48929945346069) (lf 963882481986748460) (lf 48929945346069) (lf 48929945346069)) (node (lf 11806492703664571351088) (lf 1130531062167699512) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 17248919785) (lf 130855843250256) (lf 17248919785) (lf 17248919785)) (lf 139651064234110))) (node (node (node (lf 2483101701) (lf 9371630615761105649680) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 882790748243132424) (lf 3825508361) (lf 3825508361)) (node (lf 1712209) (lf 134149546344456) (lf 1712209) (lf 1712209)) (node (lf 9445881521099197104318) (lf 936857579513495600) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95118293049483) (lf 918828892184477720) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 891797948303196180) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 118756651761676) (lf 1827027) (lf 1827027)) (node (lf 3195205) (lf 8707908156658962727000) (lf 3195205) (lf 3195205))) (node (node (lf 14161191059) (lf 6641611579735509680158) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 1062939682415673380) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 11006246948) (lf 7047274535) (lf 7047274535)) (lf 864780748316999696)) (node (node (lf 119309428007063) (lf 963882482120966190) (lf 119309428007063) (lf 119309428007063)) (node (lf 1459221259681833026) (lf 1153059506470518852) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852679221) (lf 747687701318516772) (lf 7852679221) (lf 7852679221)) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 6641602564839673528336) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 1153059502443986952) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530389) (lf 8707610875103090622472) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 1153055653616320560) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980976582788) (lf 1143997876692123672) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973625493) (lf 1130511268676403222) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621446814) (lf 7969732108252646506510) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3473751)) (node (node (lf 117110136316053) (lf 1008911880250982430) (lf 117110136316053) (lf 117110136316053)) (node (lf 499757) (lf 1130531060959739942) (lf 499757) (lf 499757)) (node (lf 1908967) (lf 12348489776) (lf 1908967) (lf 1908967)) (lf 864780748853870616)) (node (node (lf 103364630364308) (lf 123159530864692) (lf 103364630364308) (lf 103364630364308)) (node (lf 117661100425350) (lf 1044949473161969744) (lf 117661100425350) (lf 117661100425350)) (node (lf 17114783975) (lf 9445561718239270469668) (lf 17114783975) (lf 17114783975)) (lf 123157382455348))) (node (node (node (lf 13355835527) (lf 7896017190651223769104) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1130531059214909452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1540295949653041222) (lf 7969876220142187741192) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 3195157) (lf 8707755023276515573828) (lf 3195157) (lf 3195157))) (node (node (lf 711647915559436422) (lf 116559776546860) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16577405079) (lf 2056240) (lf 16577405079) (lf 16577405079)) (node (lf 1876163) (lf 140747421515796) (lf 1876163) (lf 1876163)) (lf 3285391)) (node (node (lf 87421443301511) (lf 7895990184446622285868) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575599) (lf 129752774836272) (lf 12953575599) (lf 12953575599)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999)) (lf 95668451639342)) (node (node (lf 1368227) (lf 117661435084872) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 1153059508886437992) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577667257) (lf 882796790993518630) (lf 16577667257) (lf 16577667257)) (lf 13691805768)))) (node (node (node (node (lf 1597573) (lf 123159664312355) (lf 1597573) (lf 1597573)) (node (lf 3825524773) (lf 1130484879457419272) (lf 3825524773) (lf 3825524773)) (node (lf 1062963875027697860) (lf 7674521149379438624776) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8658002029) (lf 9445831935316424818726) (lf 8658002029) (lf 8658002029))) (node (node (lf 9597722763) (lf 85772108103704) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 1130517865209397262) (lf 35737416622125) (lf 35737416622125)) (node (lf 189121973256216) (lf 8560262102494514708488) (lf 189121973256216) (lf 189121973256216)) (node (lf 3359035) (lf 9076734941847163109446) (lf 3359035) (lf 3359035))) (node (node (lf 114908697059465) (lf 117661435658326) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288703129) (lf 17181139072) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443580645) (lf 9076536757075279380502) (lf 16443580645) (lf 16443580645)) (lf 3473791)) (node (node (lf 31337759285257) (lf 1008923975818592300) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 891820488761327684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140753462198504) (lf 129756868477016) (lf 140753462198504) (lf 140753462198504)) (lf 107212987498526))) (node (node (node (lf 4630618117) (lf 963856091828633616) (lf 4630618117) (lf 4630618117)) (node (lf 7046897713) (lf 936833943771676680) (lf 7046897713) (lf 7046897713)) (node (lf 123709085556881) (lf 738665108900970504) (lf 123709085556881) (lf 123709085556881)) (node (lf 211114890608704) (lf 972891874627551280) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 112709673787525) (lf 918829991696121880) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 1130531059751780372) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 6789077437138304417806) (lf 1728715) (lf 1728715)) (lf 3342661)) (node (node (lf 29138736029715) (lf 954858789117739038) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466539) (lf 1107975678689460260) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 112161125957648)) (node (node (lf 828746454143238280) (lf 1008923975952810030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1459221259480481796) (lf 1130522267014070342) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662517) (lf 8707610890496253411364) (lf 16443662517) (lf 16443662517)) (lf 963864889196724268))) (node (node (node (lf 1543577607) (lf 954857688666570768) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 10403020812) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307415701) (lf 891787497708060680) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7969876246530466807864) (lf 3350935) (lf 3350935))) (node (node (lf 25840603766799) (lf 123159530635288) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 1130517865746268182) (lf 134702322458773) (lf 134702322458773)) (node (lf 141302345441489) (lf 972855590743572494) (lf 141302345441489) (lf 141302345441489)) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 1144001175227007006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058221) (lf 1130537658029604902) (lf 12685058221) (lf 12685058221)) (node (lf 16040960235) (lf 14496235568) (lf 16040960235) (lf 16040960235)) (lf 112160387129368)) (node (node (lf 157232243326990) (lf 116561118036032) (lf 157232243326990) (lf 157232243326990)) (node (lf 44535120453701) (lf 1107999867945271376) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023655) (lf 7969885242734605287460) (lf 2023655) (lf 2023655)) (lf 112163072270400))) (node (node (node (lf 7305658333200028598407) (lf 7896071233846752313360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 1130534357749841932) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415303) (lf 9076680864566774104072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 7969930296323065118788) (lf 3326231) (lf 3326231))) (node (node (lf 783713206178758790) (lf 864786796436258862) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974287270054) (lf 16845930564) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1892547) (lf 8560181044298291658772) (lf 1892547) (lf 1892547)) (lf 3277173)) (node (node (lf 14429659287) (lf 810742495758942252) (lf 14429659287) (lf 14429659287)) (node (lf 1564831) (lf 134150821412912) (lf 1564831) (lf 1564831)) (node (lf 17114718443) (lf 135253084520516) (lf 17114718443) (lf 17114718443)) (lf 13087506504)) (node (node (lf 3557138469) (lf 15034122312) (lf 3557138469) (lf 3557138469)) (node (lf 57730333810761) (lf 9445363544462503018504) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580633) (lf 1153012772662280230) (lf 16443580633) (lf 16443580633)) (lf 15033983048)))) (node (node (node (node (lf 1597575) (lf 1144031966183538774) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 738675560167014408) (lf 3288653833) (lf 3288653833)) (node (lf 1062963875027648652) (lf 91268592222216) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 70927023792239) (lf 972878680487821360) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 7453250302387237781643) (lf 1144000077460652056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 1130533258372415502) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101272279) (lf 9445777875628221857800) (lf 15101272279) (lf 15101272279)) (node (lf 3375425) (lf 9445705852119044259910) (lf 3375425) (lf 3375425))) (node (node (lf 936828446616682632) (lf 1144031963566293078) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516157) (lf 137999715532836) (lf 516157) (lf 516157)) (node (lf 15906676933) (lf 7674674279463350894614) (lf 15906676933) (lf 15906676933)) (lf 734170311808974864)) (node (node (lf 10330573028832560988180) (lf 1008905284254859310) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 972885282054144068) (lf 1597507) (lf 1597507)) (node (lf 140753327947984) (lf 135255500439656) (lf 140753327947984) (lf 140753327947984)) (lf 963857187447791646))) (node (node (node (lf 9463472261) (lf 6641539514444890226704) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848202760) (lf 1130531058946473992) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14430150867) (lf 8560027915313891016712) (lf 14430150867) (lf 14430150867)) (node (lf 17249067233) (lf 1062968266563715120) (lf 17249067233) (lf 17249067233))) (node (node (lf 95118293049477) (lf 9371756720948718764056) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 10403102742) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 107761669537806) (lf 1663131) (lf 1663131)) (lf 3293511)) (node (node (lf 117108257235091) (lf 810734799177547806) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056363) (lf 1130504672680280102) (lf 2056363) (lf 2056363)) (node (lf 16040911047) (lf 140748495257636) (lf 16040911047) (lf 16040911047)) (lf 963859940119330832)) (node (node (lf 972878684850667656) (lf 954868686198931508) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 954875284410613892) (lf 1071965573368102982) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1103514964915290292) (lf 891802890870849572) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 864786796906020910))) (node (node (node (lf 2617368583) (lf 7084333429808762830864) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1130494775330652172) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109332) (lf 1152996279987863560) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567))) (node (node (lf 87420906365067) (lf 774706007795662878) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 1071941933532561430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140752589668560) (lf 7674521155976508391444) (lf 140752589668560) (lf 140752589668560)) (lf 3309923)) (node (node (lf 7822230220957683957892) (lf 123159530684446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 108862053597232) (lf 1564735) (lf 1564735)) (node (lf 7315693613) (lf 107764488110136) (lf 7315693613) (lf 7315693613)) (lf 123156242300952)) (node (node (lf 855771350710796430) (lf 116561924325440) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933703852103) (lf 1130537661385048152) (lf 48933703852103) (lf 48933703852103)) (node (lf 17249001717) (lf 8707836070477622345764) (lf 17249001717) (lf 17249001717)) (lf 116561117995072))) (node (node (node (lf 4899086345) (lf 123154966577168) (lf 4899086345) (lf 4899086345)) (node (lf 91277957943850287122169870) (lf 10403037198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164759) (lf 8560181037701221892104) (lf 135804116164759) (lf 135804116164759)) (node (lf 3408159) (lf 9002947964452679057476) (lf 3408159) (lf 3408159))) (node (node (lf 26939175854089) (lf 963869286773473332) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989973884518550) (lf 16846028880) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1925283) (lf 101165136543766) (lf 1925283) (lf 1925283)) (lf 3211639)) (node (node (lf 10671546503) (lf 954868685662060588) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 140754333728816) (lf 17114325151) (lf 17114325151)) (node (lf 17114718383) (lf 127556637229126) (lf 17114718383) (lf 17114718383)) (lf 14228414620)) (node (node (lf 125906229436549) (lf 139653010145352) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 7969633025762309292040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248886969) (lf 8560172046994641551398) (lf 17248886969) (lf 17248886969)) (lf 14228750403)))) (node (node (node (node (lf 1335443) (lf 7084234350616960499728) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 85221278351368) (lf 7046750217) (lf 7046750217)) (node (lf 7449665551) (lf 108860778528776) (lf 7449665551) (lf 7449665551)) (node (lf 1720444884563640382) (lf 936856480001851440) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9887652990688889487364) (lf 1008893188150378520) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477585) (lf 10403086356) (lf 4362477585) (lf 4362477585)) (node (lf 123709622493337) (lf 9445804897225986129928) (lf 123709622493337) (lf 123709622493337)) (node (lf 3506497) (lf 8707836094666878156880) (lf 3506497) (lf 3506497))) (node (node (lf 1204243) (lf 774706002158518302) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 891802896575283236) (lf 1548467) (lf 1548467)) (node (lf 15369543845) (lf 8560181045397803286550) (lf 15369543845) (lf 15369543845)) (lf 711647910458277904)) (node (node (lf 101715094462613) (lf 1008911881324724270) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 1130533261996294212) (lf 1630403) (lf 1630403)) (node (lf 16443662547) (lf 140753461313646) (lf 16443662547) (lf 16443662547)) (lf 1144001175226966046))) (node (node (node (lf 10000375941) (lf 954849992085061648) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1130537656016338952) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 747672308155727880) (lf 14430134419) (lf 14430134419)) (node (lf 2105537) (lf 1062977062656868400) (lf 2105537) (lf 2105537))) (node (node (lf 7526974222789667537028) (lf 9371810764144247308312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 1130494776001740822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101321375) (lf 135249460641806) (lf 15101321375) (lf 15101321375)) (lf 3457359)) (node (node (lf 99516339658901) (lf 9371756724247253647390) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575917) (lf 936839992360697894) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959)) (lf 1144003925214478352)) (node (node (lf 1269907) (lf 963869282075738164) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 1130538759688732742) (lf 1630279) (lf 1630279)) (node (lf 1684411689229664342) (lf 1153011673150652452) (lf 1684411689229664342) (lf 1684411689229664342)) (lf 123158389964846))) (node (node (node (lf 11208302727) (lf 1008901983706660880) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 882790748511567884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426915254343) (lf 8560117987306438590472) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244301) (lf 9445777902016500924472) (lf 3244301) (lf 3244301))) (node (node (lf 96217938927759) (lf 123155906789406) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819308711) (lf 16845668388) (lf 12819308711) (lf 12819308711)) (node (lf 106994141370981130044981282) (lf 114359142055956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309929)) (node (node (lf 10256777027746147745798) (lf 1144037461258649630) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228243487) (lf 118757658394672) (lf 4228243487) (lf 4228243487)) (node (lf 15906676941) (lf 127555697705016) (lf 15906676941) (lf 15906676941)) (lf 1144021517937393688)) (node (node (lf 8191210140077751713934) (lf 1008923977160769600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964745) (lf 1071984265065775208) (lf 48933166964745) (lf 48933166964745)) (node (lf 17249001689) (lf 8707908128071660404772) (lf 17249001689) (lf 17249001689)) (lf 123158187761728))) (node (node (node (lf 84122371432581) (lf 1144026465202847760) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 1130494775464869902) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 9445624753240890982408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522847) (lf 8707836088069808390212) (lf 3522847) (lf 3522847))) (node (node (lf 44533509398541) (lf 963875883843240000) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825639449) (lf 16846225512) (lf 3825639449) (lf 3825639449)) (node (lf 7852597349) (lf 118757322850326) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 112161729347628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96718788228421268288241712) (lf 1130512370469748792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960209) (lf 135253218738246) (lf 16040960209) (lf 16040960209)) (lf 15033663555)) (node (node (lf 1026919682161262724) (lf 123159665279062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 7305577260705321746440) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153056760913526968) (lf 9445669805729839185958) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 15034056899))))) (node (node (node (node (node (lf 1138821) (lf 15034122307) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1144037465016746070) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323589) (lf 6051207670890045292552) (lf 130306155323589) (lf 130306155323589)) (node (lf 2089211) (lf 8707908129171172032550) (lf 2089211) (lf 2089211))) (node (node (lf 83572548509830) (lf 1144037460319125520) (lf 83572548509830) (lf 83572548509830)) (node (lf 1071961176664227982) (lf 1130511268139532302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 9002947931467330224136) (lf 1777753) (lf 1777753)) (node (lf 3457327) (lf 8707800060372300988486) (lf 3457327) (lf 3457327))) (node (node (lf 10035389090457605734408) (lf 15033663560) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953526425) (lf 16375832692) (lf 12953526425) (lf 12953526425)) (node (lf 7852564517) (lf 7305649325995941199894) (lf 7852564517) (lf 7852564517)) (lf 3539325)) (node (node (lf 31337759301641) (lf 123158993928236) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197728441) (lf 1071957876786708536) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709713) (lf 135253889826896) (lf 15906709713) (lf 15906709713)) (lf 774708756708950046))) (node (node (node (lf 4630585349) (lf 774704907478728720) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 1130511267736879112) (lf 7046897701) (lf 7046897701)) (node (lf 5436416017) (lf 135249057988616) (lf 5436416017) (lf 5436416017)) (node (lf 9408965512754617893054) (lf 972886377069330480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 112710479093899) (lf 1008900884731887640) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 1130512368053829652) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 135249326424076) (lf 1827019) (lf 1827019)) (lf 3227973)) (node (node (lf 14161207443) (lf 7084333437505344225310) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 1130533259848810532) (lf 1564843) (lf 1564843)) (node (lf 7986864231) (lf 101166076067876) (lf 7986864231) (lf 7986864231)) (lf 89619861930000)) (node (node (lf 101715094446217) (lf 123158993944622) (lf 101715094446217) (lf 101715094446217)) (node (lf 1459205866317692932) (lf 936857584546742342) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7852564533) (lf 6789149506826970382372) (lf 7852564533) (lf 7852564533)) (lf 864785697394393132))) (node (node (node (lf 13221798021) (lf 7084324422609508073488) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 698136016963354636) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 9445480638052814864392) (lf 134704470319301) (lf 134704470319301)) (node (lf 3285391) (lf 1153056753127964720) (lf 3285391) (lf 3285391))) (node (node (lf 1171471) (lf 963882480644571160) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 891797948437413910) (lf 134702591025317) (lf 134702591025317)) (node (lf 123710025179345) (lf 747675606690611214) (lf 123710025179345) (lf 123710025179345)) (lf 3539287)) (node (node (lf 99516339626117) (lf 112160789823518) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559221) (lf 1062940781927301158) (lf 12953559221) (lf 12953559221)) (node (lf 1908965) (lf 13153894448) (lf 1908965) (lf 1908965)) (lf 878307490654584856)) (node (node (lf 103364630364300) (lf 1008923976355463220) (lf 103364630364300) (lf 103364630364300)) (node (lf 126457193447558) (lf 1130531063778312272) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114783959) (lf 7969876235535350530084) (lf 17114783959) (lf 17114783959)) (lf 123158390014004))) (node (node (node (lf 11208417415) (lf 1008905282241593360) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 1062934733606715404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1540279456911376406) (lf 8560172030501967134728) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3277077) (lf 9002902928456405270596) (lf 3277077) (lf 3277077))) (node (node (lf 783705509597364358) (lf 963864888726962220) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12013854871) (lf 12349300792) (lf 12013854871) (lf 12013854871)) (node (lf 1876131) (lf 1153002877057630228) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 10671562903) (lf 1008901985585709100) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 138004547862576) (lf 12953575583) (lf 12953575583)) (node (lf 8523735147) (lf 118760409858116) (lf 8523735147) (lf 8523735147)) (lf 105564056289344)) (node (node (lf 1400995) (lf 15034056776) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 1130534364192292972) (lf 57730333745221) (lf 57730333745221)) (node (lf 17248985321) (lf 891803990382477350) (lf 17248985321) (lf 17248985321)) (lf 14228414536)))) (node (node (node (node (lf 1138823) (lf 123159664312387) (lf 1138823) (lf 1138823)) (node (lf 2617548809) (lf 698140414741495816) (lf 2617548809) (lf 2617548809)) (node (lf 936861435992506508) (lf 8559964864919107715080) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1056885) (lf 882806686598234160) (lf 1056885) (lf 1056885))) (node (node (lf 13624254603) (lf 112160656261144) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365777) (lf 1130522263255973902) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709622509781) (lf 8707836055084459556872) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391803) (lf 9445669823322025230406) (lf 3391803) (lf 3391803))) (node (node (lf 114908697043081) (lf 15034056860) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526453) (lf 17181925504) (lf 12953526453) (lf 12953526453)) (node (lf 15638241477) (lf 972859988790083606) (lf 15638241477) (lf 15638241477)) (lf 3506559)) (node (node (lf 48929945329673) (lf 9371909854331165917228) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441922748) (lf 1130512371275055172) (lf 140750441922748) (lf 140750441922748)) (node (lf 130857723298000) (lf 135254426697816) (lf 130857723298000) (lf 130857723298000)) (lf 112160789782558))) (node (node (node (lf 2483200005) (lf 123155772473360) (lf 2483200005) (lf 2483200005)) (node (lf 7046832137) (lf 972862740790706184) (lf 7046832137) (lf 7046832137)) (node (lf 14027432081) (lf 6789140484234552836104) (lf 14027432081) (lf 14027432081)) (node (lf 2105599) (lf 1044949469739221040) (lf 2105599) (lf 2105599))) (node (node (lf 95118293082253) (lf 1008901984243531800) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 1071941933398343700) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403)) (lf 3162439)) (node (node (lf 10182836929063844724740) (lf 7895990176750040891422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466523) (lf 91269867372582) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375)) (lf 112159850258448)) (node (node (lf 972861642219094152) (lf 9371909855430677545006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 1044943975603830854) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547861) (lf 9002758795676143108132) (lf 16443547861) (lf 16443547861)) (lf 963877534184423468))) (node (node (node (lf 2617319431) (lf 7895981161854204739600) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 738675560435449868) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470204565) (lf 936823494652854280) (lf 134704470204565) (lf 134704470204565)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 2080514063) (lf 1008923974476415000) (lf 2080514063) (lf 2080514063)) (node (lf 6936804533563976614036) (lf 1130522263792844822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1153045214564909264) (lf 1152999578522746894) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 116561924046878) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058205) (lf 101165472088112) (lf 12685058205) (lf 12685058205)) (node (lf 16040943819) (lf 15570108464) (lf 16040943819) (lf 16040943819)) (lf 112163273506840)) (node (node (lf 157234323775510) (lf 963875879145504832) (lf 157234323775510) (lf 157234323775510)) (node (lf 48933166964805) (lf 1153035864219058256) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023639) (lf 9076689887159191650340) (lf 2023639) (lf 2023639)) (lf 112163071483968))) (node (node (node (lf 1122313) (lf 1008911879311458320) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 1098963530625744908) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441649815) (lf 9445615746041636225032) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 1187857) (lf 95667981189166) (lf 1187857) (lf 1187857)) (node (lf 1107989974287270038) (lf 13288824902) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1892515) (lf 7969930269934786052116) (lf 1892515) (lf 1892515)) (lf 3309941)) (node (node (lf 10671546515) (lf 954862088592195628) (lf 10671546515) (lf 10671546515)) (node (lf 2089151) (lf 138005084799024) (lf 2089151) (lf 2089151)) (node (lf 16040943791) (lf 140750642741316) (lf 16040943791) (lf 16040943791)) (lf 13691543708)) (node (node (lf 88255274414894044026257412) (lf 139652204838984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 78074452492296) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580601) (lf 8560118003799113007142) (lf 16443580601) (lf 16443580601)) (lf 139646433034307)))) (node (node (node (node (lf 1204363) (lf 139653010448510) (lf 1204363) (lf 1204363)) (node (lf 7046832167) (lf 1130493675550572552) (lf 7046832167) (lf 7046832167)) (node (lf 7449747527) (lf 9127198728) (lf 7449747527) (lf 7449747527)) (node (lf 14093889002893308969022) (lf 1044936275599491120) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1155085) (lf 711652308840333336) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 1071941932995690510) (lf 4362477613) (lf 4362477613)) (node (lf 123709622509721) (lf 8781713103371979554824) (lf 123709622509721) (lf 123709622509721)) (node (lf 3408193) (lf 8707908146763358076998) (lf 3408193) (lf 3408193))) (node (node (lf 114358941237388) (lf 139653010391166) (lf 114358941237388) (lf 114358941237388)) (node (lf 417835) (lf 828752501791981604) (lf 417835) (lf 417835)) (node (lf 15906676901) (lf 7305793441184017317910) (lf 15906676901) (lf 15906676901)) (lf 878285499884830736)) (node (node (lf 10330573028832560988168) (lf 9371756733043346669614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 1130522266879852612) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 135255768875116) (lf 1990771) (lf 1990771)) (lf 123156242350110))) (node (node (node (lf 10000343173) (lf 7084261372214724771856) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848186376) (lf 1130533257969762312) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 16309199059) (lf 8707601867903835865096) (lf 16309199059) (lf 16309199059)) (node (lf 17249067201) (lf 1071975465952673840) (lf 17249067201) (lf 17249067201))) (node (node (lf 112710479093893) (lf 918839887300919320) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 16845553686) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021966727823514) (lf 108861181181966) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3375433)) (node (node (lf 99516339626131) (lf 918833290633707550) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 1130511269750145062) (lf 2056347) (lf 2056347)) (node (lf 16040911015) (lf 11140464678) (lf 16040911015) (lf 16040911015)) (lf 963849490866397200)) (node (node (lf 972878684850651272) (lf 1008911881727377460) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1026932878448541828) (lf 1130534361642156102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023543) (lf 972867685371478052) (lf 2023543) (lf 2023543)) (lf 112161864310830))) (node (node (node (lf 4764917767) (lf 783705504831881232) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 85221546786828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098995421161226388) (lf 7231952413996934955016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 9445624779629170049080) (lf 3178761) (lf 3178761))) (node (node (lf 96216999387275) (lf 86871888166942) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 1130534358420930582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589619408) (lf 9932505108) (lf 140752589619408) (lf 140752589619408)) (lf 3342691)) (node (node (lf 7822230220957885309060) (lf 1144030864188882974) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592303) (lf 138001997414448) (lf 4362592303) (lf 4362592303)) (node (lf 1639370194860933164) (lf 108863999754296) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 123155503407128)) (node (node (lf 999886538786652302) (lf 963882483328925760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874311) (lf 1153040262265569368) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577896681) (lf 8781623046772594769956) (lf 16577896681) (lf 16577896681)) (lf 116561320345664))) (node (node (node (lf 4899151881) (lf 116561923932176) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943850287122137102) (lf 16845488142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804653068487) (lf 8707754990291166740488) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440927) (lf 9076734940747651481668) (lf 3440927) (lf 3440927))) (node (node (lf 44531361898505) (lf 123157383184436) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 14496784472) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 107762206408726) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 118208171532423) (lf 7896071249239915102252) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 882806692436803640) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983726) (lf 129755660517446) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 14228357187)) (node (node (lf 810742502000967812) (lf 117661972922454) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 9445372551661757775880) (lf 15772262603) (lf 15772262603)) (node (lf 17248755897) (lf 9445615762534310641702) (lf 17248755897) (lf 17248755897)) (lf 117661435084867)))) (node (node (node (node (lf 1597587) (lf 684626313029550096) (lf 1597587) (lf 1597587)) (node (lf 3825606693) (lf 137997836484616) (lf 3825606693) (lf 3825606693)) (node (lf 183623811121166) (lf 114358336749576) (lf 183623811121166) (lf 183623811121166)) (node (lf 9445881521099734106334) (lf 972885277557686320) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86321394720907) (lf 9371657641756916432920) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 1130493676355878932) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 9445831918823750402056) (lf 14564368537) (lf 14564368537)) (node (lf 3522881) (lf 9445705857616602398800) (lf 3522881) (lf 3522881))) (node (node (lf 1543675923) (lf 954857689606094878) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 1130512369127571492) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 7969930271034297679894) (lf 7449944167) (lf 7449944167)) (lf 774708755769425936)) (node (node (lf 119307280507029) (lf 9371810776238875213870) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663171) (lf 1071964473856475204) (lf 1663171) (lf 1663171)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275)) (lf 1144021518340046878))) (node (node (node (lf 11074117765) (lf 7895918111459421437968) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1107970729612066824) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 6789149491433807593480) (lf 16309182611) (lf 16309182611)) (node (lf 17248821441) (lf 1071984262045827120) (lf 17248821441) (lf 17248821441))) (node (node (lf 7527046280383705464964) (lf 112160387170328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 85222217875478) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587351) (lf 140747018862606) (lf 17114587351) (lf 17114587351)) (lf 3244369)) (node (node (lf 117108525703317) (lf 918839887703572510) (lf 117108525703317) (lf 117108525703317)) (node (lf 532541) (lf 1130517866820010022) (lf 532541) (lf 532541)) (node (lf 9076870068535266164902) (lf 134151559610406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620667891736)) (node (node (lf 1269899) (lf 123157382496308) (lf 1269899) (lf 1269899)) (node (lf 5839069255) (lf 1153059506604736582) (lf 5839069255) (lf 5839069255)) (node (lf 17114783987) (lf 7305739405685070168100) (lf 17114783987) (lf 17114783987)) (lf 1144009971319988270))) (node (node (node (lf 13355786375) (lf 7084360451406527102992) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 891797947766325260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 9445561702846107680776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453))) (node (node (lf 96217938911371) (lf 864785696924631084) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308695) (lf 11141341222) (lf 12819308695) (lf 12819308695)) (node (lf 1892581) (lf 118757188632596) (lf 1892581) (lf 1892581)) (lf 3244397)) (node (node (lf 87421443301523) (lf 6641611587432091074604) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341871) (lf 138003205521456) (lf 8523341871) (lf 8523341871)) (node (lf 15906676909) (lf 135252279214136) (lf 15906676909) (lf 15906676909)) (lf 89620802142238)) (node (node (lf 303139) (lf 9371909865326282195008) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 17249001657) (lf 9445777891021384646692) (lf 17249001657) (lf 17249001657)) (lf 123158390112320))) (node (node (node (lf 684626317392527492) (lf 123159530569744) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 85221681004558) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 7969930263337716285448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309861) (lf 9445705851019532632132) (lf 3309861) (lf 3309861))) (node (node (lf 44533509398537) (lf 123158188490816) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543129) (lf 15838961772) (lf 4362543129) (lf 4362543129)) (node (lf 7047258181) (lf 127553416003606) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 1253401) (lf 963864884029227052) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 936849887965347896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248936169) (lf 140750776959046) (lf 17248936169) (lf 17248936169)) (lf 15033983132)) (node (node (lf 8412526040113556504708) (lf 1144031966787518550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 7674512142180183867400) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153056760913395896) (lf 8560262118987189125158) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 139651667968067))))))
set_option maxRecDepth 524288 in
private def p24205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e5e29a83c29eaf123c7ab4f958356021a179c39d05e53dc61ee8f7085b30e7416c41ff83c607fa21bc609086d11ae1d0846a8a9f0e7c2a74f1187363c4276cc3651db10f1603483c49e1b0e6c786438583720e12094c1bd0251168630485a08c3f181c30f46238c0e188a312c6070c4908260f2820887f70e7c1fd41c38372070a0e4c1b9039107f60f181fc83f3078c0fc41fb83c607ea1dac39b07690eee1cd83ba8aa3182c2a84441874211020fbc1e303ed075e0dd81d683bb06ec0ee41d5837607521dbc39b076d0ece1cd83b28ba70dbc2e940c58c0e031277ec39b1df93e4e20483b69f230cb419382ec9f1f10d423d4f8982be00821d5c0d50041099e27f86ab07550986130831f04cd3b7e2e78600891b120c76f848c875700c41d54f7380be3c3e29a8ef488db0e7423682f29d970dac76546818d261a02773c2db06711b7601d8f5a8d571b7435546ff897e3c3a1d5c39709fe0eaa37ac3990de916762ce84b7024e110237cc06b1dcd1bd622f83c08da701941e5466d834e3e222dec4771ee5111622284b6878f14c40aec39d00be0f1a000c5270a9616f437a86f90dfe1a4c369866d09ba00040ae4f8d8a0a16a27bbc2530a063dda7c5c1a91f1300dc042470b8a1e1c2a7c3c6351ed312ec26a470b889a3da2346c70b0d1a0c627c2c3690c6e0e3a7c1c11f030a00c40974f81835200dc0404f7f8b9e0bc27bec19b01093dee2e7848087730e6c1dc4f79895a129c23d46fd865a09fa335c031023e0eac0ae86a30dfa19aa7bbc54b0aad3dd621c84b68807100c25b4f7388e212da2dfc5bf09f13dc60288f668b7318542dc464b8c961aaa379c6fd0de53dbe1cb802707553da61cd8f689edb091419c4f6b804e120a7b4c04507713d9e1cc852908ba0f027b2c4c303b13d8e226814e8d6b1ad436ec5430d9a1b72241c3970a0a0eaa240c481094a120a7b0c06b1ddd3d7e21a847e889714642258f2281d70e6c0754f5d8a52118c1e04f5b83460f2602d808485e714e402f83c885e30bc419282f29eb300140be43c3873a0f0a16cc065078d0b5616c831d05a93d5e25c84d09eab05a4260847e9ea704fc22a4f5189ba16e436986ff0de93d3e01a807f001e02fa0c9c19319b2063c6ad4193831a064c66f4f0b8b923c2a2ddc6fd0de616ea7a6cbf9184a0ae46094f4b83c600fc0fb418b8316337c6ad818319f9062e7a58cd90316334a7a5c191030a33d27a4c12102993d1e00b80a70da13d1611c827483ff14740ff4f43889212da7a0c36b05d53cfe090817c9e7b18ec26b4ec59d8a09d279dc12102a53ce631e80889e6f137c27085770b1d3cd604680e681c702340714f33811a02fa798c1390705071e0dc81c69e5f12f42684f2d811a02f221bc4370b411bae37f86ea9e570234072423f83ce08fc0104f2986ca0e22376c01309f11b9637286ec9e4f0a8c19c4f25808a053a5c5c1e50a6e13e2235c12708d61102357c6af0dfa195a559c23d04fd0ace5c582b315653c8e1cd803b07713c8627c86090b3e12da78fc35706f9184619f861087530e5c1d44f1d8dfa1aba78dcf1b1e3a34f41058d2c9e3b088c10b8d229e3734946a782111a6d1676304859c9e330e5c27f83e3075116762ce84b69e2f08f404880e29e2b04840a740c589860dd431240c18182001c062469f86da1a7a2e9c607097e174c3114f1386ba034c0e846cb86ae1b2a0ecc1bb03b10e4e25d86070c720da431241578c9e19da0a8c1510012055a1c8c1e30072146c16381fc81130e4c18d8390810f022400280869e2301141da454f8a9e0fea37dc6070b7e188c25285a08cdf1bec3374f0f86e6189a786c50f07653c2e1b786209e13111c25b4f0785560ce2782c5b30c013c0e15182ec9e0301140a946cb867e0e02323c6470d96122a313c6070c4d0f161ce83c49dff0e6c0f1804700411bbe21a84b68ccb1bfc332464b8c961bba54bca99152e12da77ec51d008e0eda77dc6cd0d550f1623783c48cd314c477a412382460ce2326c64d0cd102560df80949df31b943654ef7873a0f1277ac39d078d3bce29a853d05013bbe1ce8eee9de315941424ec3883e194433c46bd9d861af2777c53d078d3bb61a881c49dd7052409c80209dd308f414243cb873a0f2a773c39d0a7a0f2a772c6a70cbb1bdc32e4ee383723b8a35dc70b0d751b7e09786a90ccf1b9433346c38dee1b7a352c6ff0d491b0638586c08ca3194435e46858e0a1a12327c64f0d853b8e1a581c69dc3122c76fc6a50dfe1b22310c6070c413b7611e82809db701c460b4ed986920e22186c30d1d653b5e17a832d05113b5605b81c69da7079c0f483389da308f4131466380b2020c00380e48ca7194c33141db81c2076a345c7050d153b3e1cf83a1096d3b361ce853500d20f1a765c2a31d9308f41a683389d8f0d3c09e83828da3071c0e1834f02a51a7e0dd816703b103ae28c83b881d303a400780ea8cab195434f46438c861b4426e4ec59d7e186a761c6e70e193b0613a8ebf8e1a1a1e37386869d7b04840104ebb8376076a75cc43508a91c0e38287029d6f1a54339c70b0ce53ad6387867b8d9e19ea384c70b0e113ace1a383889d630d3412f4eaf87023ab6384870b0d293aae0dc80bb070b0d440e341c5837204fc0e243838372071218ac385062a0e0a754c3f708193a9e2a88333096d) (q (ReplayFast.packedGroup 6 0x4334128825321aa293a86bc3cd0fc94336190833304c612d486684130f5143560fd81e309ca0082869c35906fd1ea60de81bf0f561ea40104a19a1a6082c1108a18a1a72c4410a8a14a1a34344111821716214346591820b16854336190833304c606fc0de839b0042139c86684b5076e10448688223041616045a150d1837e06f477f8ada968f0c841998263219a06f40df8b4721a200840f190d2a1a30c841998263219a2d1c86890d384162c92868c4e503f5433e77d83a8a19b12d40de81bf03ca00841cd84e50826433453390cf03f62c92867c24f0f55433625a839b0826433412887aaa19b139486682530f5543360fd8a4e8f4706f40df87a30f4200827b3c251149d191e22e86471ecd432e29e806b200d432616381f88abb15cc77a45598ab2157427c50c78982173c0bc847e8127024c04684b70646071a862c2430509430e1cd839f081942e611c80d1217143061b684c102f2076285fc36d02ce075285ec4c102d2075a85dc4c102d2076285cc28f216f0d7c2b58ec4a16b0db40ba81d4a16702dc0e450a78926429a858ce6f19020f4c74250af879a0f9462c50ad894e1044207804520d542ae24a905289a312e424a84d09bbb126c26b4dad986e377410e8dac89e313c42da4287885e1052141c287064e0a0a854c13f0385424e1a79092a14718d42ba90a2a14f04fc22950a59f220a02851c3730c4909d62b582749d5b3ab430c50a18162070a760c56b1d82187284fc43d0251427601b8082a1370d941a59099862618fc1c6509786c2186a84ac4bb09a5424e09e81c89ed318e47b44ef1818e3bc2848d08b04e9423e28b81f8a11b1724311508b8cf61a227c3c42b1f0d422625d863109a5421e31790858aea3c2a841c4a109a5420625c84d4a0ff10c426a507d840a3d0283dc6490d1d41e62af855b8ab613e283bc07d023541d61ad8618a0e70be478f4fc786c63f1a055c49b20a5028605580a0a0e3128482940a181420082837c4a7082141b6218811aa0d714541dc5069895a1042829c63b20a5419e0a28454a0cb14641db50638aea0dcc140806305093ace1a88eb2887310e40945061841e37aa82fc20501b609fa82ec0af0392098c12e813b20b7145c0fe5059827a0b4a82bc43508f9415631e904e8daf0c4c36b50538862135a828c4b9092e134a827c3130111413608b811b04ba0164815504b8ac202cc13141d381a6074a824c363208f0c241c45045897a1a7a821c36306120e32817c371205d41061b08619207f3ad40e8503d8a720f0a81dc56b0c3540e60a58382a06f12e424a84d2a06b0d941c750338c7e40c2816c4b9205940c624d84d2a05f0374373502d891e134a815c039010940a62db8618a04f146c0fc502587f612da759c0af038d0c061b183011d65408e1848088a043010c0fb501f86121b5a80ec1590b6e0bba80dc51103f140660fc81f709be0014104501780d23bda183c363060e0e3280ac6610cf13cfe0cd8f3e9dc306440188ee10751404e2889011807207ea75ec0611d790c6613a86870631403e0328f0e8d431474350466780c6199a806c03f03f5402e34a8380a00714748014ffb80863fea804c03f0229401e28e80471fa90b36021851b059a07f2802c0410769400e02383b8a00311347884fff8a1e1a827fec0471fad113e022844e8d4301043504ffb8a223fe616281fc9fef01ac3344ff580d219a27f9c53105b13fc628483a887ef0fdc2a84fef85460bba7f6c53d04111abe35780789fd701740424fe980723d6a7f3c2a306d60bba7f2c4df1de93f8e1a68ed09fc302cc20a416382c604a27efc161047d3f7602d81a101093f6e01c805d1fad3f6628881fa9faf14cc2888fd5841207f476581fa9fa714740fe4fd1864e098a7e7c51d03f51ace37a845f0c8f191c3594fcd807207da7e5c03b01053f261a783829a1b15842c743ab82420eac79f466784fa199a684cd0908be34327dbc4ff1f6d1bd602b86f49f8f0c1c1c44fc582423c027e1c2a3059d3f0629d82089b9f091427c4d079b9e341a7dfc367071d3b96281808b005a094c04e8ee507513ef627d86b49f770c7c0e34fb989f6150a7dbc6ab1e313ed636d85429f670d941c64fb186ea3ebe2618eba9e3300b478c4fad86360bd27d5c03b1f53143c1db4fa7894e13526ecc34b070534362318dd89a13342422e8d0c9f4b01740414fa383ca00847d0c2a902511b5636a8dc31b4e085c6d94dcf88be11846e746918d221a9a694cd29195d3e7e18582f09f3b12f40eb4d299f3634a4695444f889e03aa7cdc05f1ded1b4602f86d09f330fe404a4b1f963a2c7c25b4ed786d63b5a7c9c035022d3d7635283a89d4f14d41e54d29883234a2165c2cb08a11c161b582ec8def027c01046e7897a3aea36bc63f01111b5636a8db9042636aa36ac21b045a3692333c5370411000e33380028da314c41e5466b830a19aa2cececf0b391b3e02c8ef48d9b06e436846bf8c163a9a350c39b1f251a4e1cc8f5c83df077c0f743a5872e0e921d3c397074d0eb61cb83ac8407078410143c187320f020edc37103b519f6350867c8ce31b3c338465b8d26196a324c6cd0c91197e366865e8d731b9c35c46838dce1a0a330c6e70cc1191638286448d231bdc35f44dd8dae1372347c6d509b90c6634883188c8b1a3c18c40038c8a000a324c6490005) (ReplayFast.packedGroup 6 0x195c4be83cd07c62eba32bc6571719013e123827d009e28a213ec0392199013e13e8eef009d09f61de827d049e105c5944a2994c2093c69546cf86660ca401285330046082414286cf13132bcc577841716050e9e56d821f15cd013e25a84ab0962297c1278b1e804b2b8c027802521a212d425584b10cd20e9a357c1bd037e0e6c01d8020874f2ce41058b1e809f013c579841914e9013e0128ae3009e2d1c868404f86660ca458d402595e606fc0de8eff096a103c0f180230072008401281bf037a078c01c80211dfe435c5754025873a2bba011c333065206fc0dd8b251732008c5d3804f1792009414080ed083a2a2a012cb25004628b45cc8ba7004a2b8c5258a67146601440de81bf044208ac6958b7f1dfe3fec17082e317222aa45658bcd07a61aba13ec27d14bd00960de81bf004a3bfc52e402380462e64514804f082e28e2027cae304d6299c5928b990af228ca011cae3173212d40de84ab096206fc01183d907ca2e3477f8221163d008e5718b2514ce2e645198023009e297a13ec41714d5013e135841716b9008e027802306420ccc0f5825d03722382011cae3164a299c5cc8a3304d612d425584b100462c7c20b827c80472b8c5928a4b14ce2e6451983a7037e06f477f8b8d004608541158b3916f60b847fd8ac71e1e2a921d3cb25009e2b8c5258a67173228cc135822b074e296c20b84190af212d419984ab065212c40df81bb0502262252dc1bf037a3bfc01182e10af2195c20b8a5b1e1e2b5232bc417173d0e9e011821516660e9c353865d0cad0e9e0df81bd1dfe0e9c5bb4657813a2a0c3338417170d013e0118ae3164a09ac5338b991466142c123824f009e196432b86a51e3a298c5578579037e06f477f8b11082e2dec5c690c909062ee2588cb9f170e120c8648be8955f12d425584b1163e2c5c0288a1905c20b8c55c86931659298e1158ae284fb15e4594404f95c62e6413e8051009e013459c8ac705c2295e1158b7a84fb2b8c1278023164a292c5338b99146601e410a822b04fa2ce458e8b7b05c23fec5638181154909f65718215049e06f40df84170832298c77f8b111652295c13e8a7894c72c9425a8a6294b72ca45c38ffb155d28ce5198bc5175e0f6425a81bd037206fc1108a5b16453c3e026818100f2196435283a69733299c3348afa96cb142c19784b10a9a13e42f785e30b412d762bc8a6a968f15e41354b2594ce09bc57d4b1b85022d9252ec023004e2972537caeb07a62bba527c22104562c5a012c0250046293a533cae3045e2842531c40f0372240252dceff081e2402525c0ff01f629821e0c0510781291e2a68b8a944b084458946af8d260604357446f837a06ec237817c941307c412e49838a2a25be20383b6900b2d741ce8b55073612ac25885ef0bc611445b8847b08ba2012471c61513d11e8e274856284df161c135cae304d62bfa04ec08b01e60272135c3210666098c3d1826b142209bc01d825311c5212e29b855d041109be25a8a09007600e401b841304de293c1118a63109617b425884531305212e5258a4f06420cbc2588a6f05ae115c4b7426b949a09ac3d1884b144a291c1178a9116ca09f410a8b42948f08bc5238b99008e294e1108b22948f03ec1e98ee4944b3c3c1178bae9097212c0378a1904a61e8c190833304c612d40de84b1037e3bfc0218511082608ac51290c908ae260a512c2151665212e135884b037e06ec13e80ec909709ac07d825300de1604190833304c612d42088115109509ae3d1800b001a0c841998263096a12ac19484b10d7e09ac1408a25044208bc1158a47065e12c45278a6314b6144429982e314cd291e25a87a3095612c435f8333065209ac1408a25044208bc1158a5308260c841318a46952f433c3714a6789f243242d04a538016003419784b1008e2c8c54b8b16944b0ccc194826b050212ac25a84b10d7e1e8c005800d065e294c53383a3144a088c10f8a3314422a5e299850f05c613e42f785a094cf294c504825306420ccc13188e3896a06e420988e294a70ccc194826b050a2c0c529810d0b1e19a4579841715dd294e0df81bb06660ca413580e5050925be15c896e944b2894023803b142928965128039163509ae1358a5315b5295e50a8a19045e08242998b2294a7294c1358a190442088c10485331465294e25a87a30076104c190833304c609ac13787a8931303b454b426b84d62c0a313c533041109ae25a81bf037a3bfc20987a300720c84199826304d6282410a8a53041214cc1178a6284d706fc0dd825312c6189c076826a8c4f258c2558329041214ec313856b1311291e12987a98372238a3d1c3210666098c86683210666098c52b87a30f5209be1378f6714cd1e8e52b8b4706420ccc13184b5037a0ca40df8413073600840f2828116ca09ac3d1826f148e299a137c24f04a62c92135d0d504de09ac5a450d5896a12ac2588a7b04da2a5a5b2c1bf037603b252bcb4706420ccc13184b5037a0ca40df81bb16ca295c5b48b1321b20954209839b004207941408b2f0f4609c40768a7e968f0c841998263096a06f40df8b4716ca295c86a8b1321b21044209839b0042079459782110b022d8286ccb1304aa1ea286ac3210666098c8664a4794a6291c527826b04a21e8a866c1bd037e43525a3cb4706420ccc13181bd037e))) (q (ReplayFast.packedGroup 6 0xce4048cebb01222c0a5bbc137028e00825b9ceb707012dc675b81d096db0d5c1ac893096d31b2c5b2c6950ce63c4a5b0c5c914412d76196831f06662cb25acc0df00412d560998020969f0a9c2d04b499572224a325c64b09051a7616882d3008607ea338c6710d391bee15385ad0df51bfe2e386fe968f0a940104b43869a3b2476982a709f12cf6789835d21212ce609b80209667194c34e4b2f9b0634ac1088d3a96470e0c59181c6965b3b4c6e7833896530a5414d8966964b080411a4b23807a02fa590c1c7070600f47994b1f8c0e130c1ba8ebb16063b4c00d809109f20a9c19c4b1d819a074258dc3391da62c5e12084f8962703a46588b1181a2033c4984b0383b23aec03080e695f73adc1bd43bb80820eea57bc0cf03a10afe15f833895cf0a543654adf8caa0dfa56dc35903a12b561a880bb04c52b460ac81b0959709042a84ac7869e40e255fc4ad08192aee04b81c695730bfc6a24aaf85460b4c48b814b14092aa627c8a91040e0bb2552c5b314092a462e185cd09f12a2e1a681f3047a097a541c56f0ae613e2097c02f025d12c61f484b0812706e40494a7f800e3d1a53dc435214d29e60798ee494eb0d3c82c402b80563fc2538c05f149911be034846e94d70fa47b544838062120a349c05b1e7d015e02b869294cf06e476a41db8376076a531c34b0389292e1ce8a4a94c3011c7e741ff808e07fa52fc3610ce61c2452b81cf0b6e056423f4a5d8706071c0468eea94af0d8430c4a538b8617342ac4a4f8856133a521c33d05360dea51fc0af212528e605890a8945f17241774a298aea022e31780c48053074480a81048007022c0148002944b056c0e74a2189860dd43114a1d8b66419a50cc16706da0baa50ac3730aea18822dfc3750986031431185710b7d100620084b6941f0db40ec412f857204ba425c42f1f49201602e853b200d1bb66608cc7041e2fc2242c1bd037e121232bc0051de918963128bab174e0f845c646258c4a2e541ea8b908c4b0f3c1e68bc08afb2bac57b83cf15dd156e2b080bc8a930cbc19482ea896b005437644b1831e2302242c1e3007e008213ec20504fd09be57f81df83be09bc32b827d04b6008c03581df04de09f412d80230cae018c242822f15222ebc20e841917ba15f45e2448583be09bc32b827d04b6008c0318b5514fe107420c8b690afa2d6213ec27d16c208a4589427d845e294a137c27d1421077e2bc827d142209bc0ef8b6904562e1a0efc27d03be096c508826f004612d403584b100c6107424244b194ae2d52242ca83045629fa137c5e3090a09f40ef825b1422008c033806900c212d41378a29096210745aa8215167112c653f821514f51216242832f065214cc17a448583be096c01180051fb2142c0fe801503c60cbc2588549058e12122a4c329065e0bba25ac549096a2cba2a4c21504322d3a242c5a10ab5096e01f825a83bf09f442581df143a285410f8a2105c209f410f8a210bea290c50784ab065212c42fc85e308fe28bc51f862308c2161c2bc84cf1472185450341df84fa212c25584b103be2c4c52782e1157217d42fc85e308fe2c845968461164212ac2c38d2b099e0fbc4f841df844a08845a782e30bea0ca425588050c4a2dcc5b482e1157e077c29981e50a160cbc2588b711fee17bc293861516aa12145b685a10732118c2cc85070a91201629981e516ca17e440245499ea220542a484f8909728645978b13041e2872089c0ed02251b3e02286ce8e6300f4089464b8c963e321d3c19b00fd096e28b825b03f509f64258adf00ba1cc4571802304fa0e9a425c73115ce084c571473186161cc4512805900ba017c02d8abb157e29c45638217109528960118035010909f612d827c90972b44137841d15a91cc63988005006a008a16bc14f05ad013e0de81bf009d1cc652e8731010a056425584b100b2017402f8a2504de178c2428d2914be082c59e884b14f5297e5ac884b14fd28968688b61144a2cba52ec7310a2e07ec12d8333064241340434731810e043c011805d0b0e1cc252dc5f905a503061998321037206fc05e80c1007e097a526c10f006a020a525c1bd037e0794035802094670b1422a4a2d800a03b2348c691075128a65b4821516912626789897d9d6e0dfa4b7c06b1fd9212e20d841917691ea6171847e8e632b8c57d821715bd1b3e0de81b91ec5195e32b8b2f045e2d0a32bc215043a2d8225ac22b166509be00980150a5a2d92001c003025d09ae0118ae3149a03cc07d8a7500b22842027c4e509ce0082012c515007625ba011c02515c6008c0f181e521a1008e011826b0072013c571822315b509ae0278ae3037e06f401084e50046088c116808515b62b9c18181fc809f2bec012c26f04d6013c01284b50af22f1225ac023004a2b8c13584b50a2e00e40fe822d060a2dfa25ac02515c6088c6954025837e06f401281e50cae0084571804f0cce293407e84b500461abc20781170e61195e3678ae30cae0094011804f0cce00e41118a7908322c72367c0251096013a32bc26b004a12d401181e50d5e103c02785790cce2b8c5268333037a0c840df8657073a008401c825d1646093c3d44657952210645d7404f95e6008c01281e5037a06fc027803900420e744c4404f95c6008c01286cf009e079435783330642097477784b5081e) (q (ReplayFast.packedGroup 6 0x25e21b3c367069e40e44d44f47958e2552663c63d04e92c4e1b086730e12331a261c36f211909d613a836701de2c4c0dc834f0c0e0dd415184c297570b3c28d82d28d133fb43654275811209d4329cf4713c109d65d583670172022459490a720ce08e482c82750d12194c0608faf13a1429e563898a975702e40448b29133a3e244d84b2996522eac4ce4b13817202241b380ef158e26a45d58b12a0cf3b1c1b3506185a2145c34e4bab852a0a3c4bc436786ce23fc045889311e60d5c05c88e9068a0a3c830890700e62eac833838121231a6c3308faea0cf18a45b04bab91e623a41478baaa0c30d9c47f88f3017223a448b90598c5642e26dcc20105d90d9e1a38db9068e23cc05c88e9122e41641b38f5107194166479835f017223a411c828f11ba2c7433c868704e940a61ad862b0701401e2488eb89ed715945da40c1818222ea13ac35f01a209d27a8c629217137ae1138dea9db340a41774db986d2401a621cc3f1856089c62146218ae218826d2c4af08a535767b58c191a7208746ae4a8b951636e48308c5295172a2c10e82291b49373e02c805d04fd30b60b5907c977303345c64b43853a0a4c4ce4b0798aa37b41078dbc951730b41088c3c8eab0d9c1c64355898205dc0ee40e386c20a8c1768f170b6e05646e740b981720dac05c836f01c608043aa830113c2267405c835505260db44a28bb91639038e1828755060202e41a6899d01de0a4c6a28d3704320db460b8945019a32c402c80e30ac227620f8c43b0b8216b45a740b9960e1d5476c87db0fbe07c41028207151602e2583c7551db207c476e90590aea251476e87db0fbe27847a88a8b16862a0c13785ad0c1a2c1a82cc7551db21f7c3ed81f11dba06ec5a14d3b86c234ec84b40b98172182430584f89fbf12642404f6387a231c276cc30f1db13d461b08f509db33b640f84f1785460baa0f8c30503e1333e62a8059199d156e2ad825c95c701fc826803703910e2611f8a23045a28d211fca1f16a208c45b140e39e2e038c13141f18eaa08fc1a68389133a1f7c077829315ca2b8c151833903e20bbc29d820900c642d465880cd128907c66a282a300ce08242998d4f044e08c46928c1703e23f7c7b1423f869a0e2411f899ca09b00d4040423f869a0e243ef80ef05262b946a28ae31a6e086415182eb182e016c7b18161047d3f3e7e78c46a05314ec0318208a00f18cc1c64bb9977219e27b5cf6b043608646114f6b9a7a08c460a42c185820ce27b1c34d00b63d8c03f427786be09da75fcdf1188e08946d842778ad609dc75f861c9ec707c47b14bb98d0e09da135c2a30b920bb2060c07313a102e60778ecb173e06fc137826b0042154c05c80c0847f0d3419c8bb9028208fa7a8c23d04fe3b7406385651ea207425bdc2070501130e2618b7a96872a2c2b78573150618245a14f519d6a425a545c55f15151d5614e8755047a3dac0dc834d0116401c17b9039203a3c3c0f18f50a03b0bfc3ac50078eaa3dac0dc8ecb060a2d427f8c087182d3d4612e80bb13f12c7e0ac81dc84ef15ac13b4aaf8b9e05e417747559ed60d3414e8755207226a4552c33f06b63fc23aac2a3053a022c0778087060a185c3aa87bd13620dbc2e48bb50c5e2aba3aac2a3060a185c1a6808b154a18a43aa82ff0eb2234c1b785c9176a2abe37d82ed0ada2e2a3aac08b069a2a9431482a3060a185c7a887590eaa234c2df8b1e954b0d5c19f83810d36198455282ff200d2a96182901d00e2317c3178aa5155d407646988c30c5e01d462f5007918601d47d74ff18c560e047f6c6950e1240ea7e7cc3b042232527d7c0d11f1b109c082427781a209da7b5c29d1ed53c3e15186171d9618247874f6b860a3daa7c4c62b1aa53dae0458b489ecf033c0144f63806e0b3a7a8c07118313d1e04580ef11a63cfc04382ff18313cfe469807313e93c3e1518ecb06d6182c5544ef18b66051416a4eef8ac209822dfc0c50ada16fa58fc0ef163d022e188808a9dcb01042294ed580b201840d74adf95be1c42045cec701152f7634a8bcd8ce62bda045c08b17ba2f32764c35915ed2f763158629210a245a5e6c08b067e2f741ad82a3179a0a741c04dcf94ae34ee75a81ce979b0dac34a86730e122f3446e8cc794ae40740e74bcd8d2a1c245e64cc183d22d1a659c57501892fc684b8ef103a12f361b58bcc97d305641774bdd922e421c0454bcd82ce40a4177408b9d8e022a048c62b1401022e479808b01222f2631589168c2f0d340f985b105a102461ab8295067e0e0434a86730e12245c30b80911791185e151836d02ce185c1774b33966604125e4c1d111b92f160b28f889623016404146178b6e15ac30b4b0381760722048c8dd019a23ca045c0ef011602441b782a302ce28ba048c0e916222ca4658408b811603bc581408b8122022a5e0c375018e3eba5dcc34d06720b3c0f8823e812303bc0484bb58c5e3c2a0afc15f08712ebe21383bf083d022e14e80ef01162c4a5d5cb1101de2e325d3c493086a3d4a5cfc1bd054a3b225acc0e116b12e660a390b2972303341ae81d0971b03a46584b1f81d22c44659426583e23cb2048c375098602441324b03962203a4659862f197e0de458942658ae215b41a68375098606ec75d8b03163e02341a6855f03e609925c3c06704112dfe261869e96f7) (ReplayFast.packedGroup 6 0x38c2425c547076e01bc89485db109616042178fcb1622333c705841d1995333e1098ccf083a390a895c18908be122a894c5db0bc6358254bc02d152e3dda893ce53079e392a892ce79079e3a3a6fcc35b1d5a40a26fbcdf9079e37da891cc4b079e313284ec4a5099d05560aa909ca24301741044dd18b9e1be2209c0110825372e6e883cf1b953ae62478eb8a07714c41e14a7f80c6189a135c30504d51d560dc8a7e887f0d2c3aa415f826a057a199c35f20750ab6156843e86430ccc13785530642098a82ec35120b90eae03083aa8cd70e5c3354c6598ca0f8c646511f85a2113c167510582da3dea778c499079539561888ef082c704cc0b14dc386b22892650c53d09f103c60788dc317de03ec650440b80820eda1ddc40b077529d653a910517de03fc65c4e4f9c9e0f4c72a4e61923631947308c8ca23b137c1e5511b895a115288cc28f12f525a614a829b12d1445e192831b05a144562d98456a21f04940a74a8b83c6443a132c34d04be099413142bf95160afc5b18a1f07130874598423f871208fa889c3eb1cd90e261c4822b045e2e125a4cb4904b944465bb83829237246c73d83d31d21443e0f3825e9cc30f44639491b87be0fac730483192360a744185029867e40a27f7d003082910f60ac848082c710f40b14963852a258a7e0cfc11fdd1436286851105a1443628783b899830d3c66082d305a2078c5bb510b867e434a884c3b7001613e2883c0ad00410a9628b901082c70a940b147a389be1e8a882ca7501ea03e460f483190620a5c48d4b1b869a2c6a5aac03d16a9440e7418e9b07be31fa061c00b0185440628a83b2877714541dd4f47806e2d540424dc381ea03cc5f54dab80be310e01c808294eb32c453a8d4a96e30d645b842c380722c4215fc2c3057d30d661a8dc31b5608441148c429b8730d4118821b188536ae617821d1b4d30d661a8dab041a08946214dab9bde083c62e4c359b8636ac10c8c3498833d1c880821104523102880cc33043a36a27a3cdd3191a083c6ff4b4789d611024b0c06100c63c5a421c20d1a4920de41b8842924f0d3c0dc88559da62d1c19c484780be0462421c84712c20a6442a4837853a210a419c833053a249a419c833052220da493c293124d38d605881c6995338d465482551b6d246e48d8299106d210e148829710852cce5998314908f0a4c145884697e31c24339823d06d62fc20aac011000a05522d5c5ab1e8d43fe1ad835912b943f6530908f1e96105287dc0230671297e21a8a5ea1f305ac10282f099472f74521431984720c6259cc05916720392078cca3182e03c46584b99800e2e6287bc03900fd43d60f4801d002605f417a50eb827643aa879c03503592c0e1a88b02a1e33aac4e150ef819a00a258ec35f1639429e1a49042a04f0dac85340b9a04e423c7a581ff204202e2876c01102a509662e7817c847707b469240998476026412c50eb816e070a7dfc0411e653c866288c5307b631326dcc5391e4119161a58fbe8563158456a42578d0a1914158825684e719d433c86450d0e0a7c6dc8272a1d3005c00880e6a1b7171c86d50e78ce64352872c36117b9438e15582eca07f0d6c81f443f887e1682870c6730e122fc286fc4c121b509061208576a1bb0aa417750db89223d7a86cc53109f141060679040a1af18bc5b04ed9a17e059c76c8a18a1ab0d8457b50d18a2e42ca867c03f219314440fe4437855616ac21b50b3807207f2853c6730e122c4c1968bf0a03b173c0b68f7f12de3f7a7f6c51104c12fc61b08bf09fa7011c7e94f478b5e13e25a4c019001602f235fc6bf09692ae601f803d059d29d607b8c168fb70cf412b4413800a053a1b3c2d300860b4213ac00f000a02fa0bac361039d03061b081d081170c1404540b9882612b422b408b81721f6c53a80c1037609d41b8834f05362b947698d4501160a8c0ba80ef15c6407460b8367214d1f6e13a82a3018229d40ba90b30fb529d605c808b14ea0a6c5a44a75a16623fa05cc08b0172229c05c90b312f2419c55c47db8fbe1f6c1b389d88ca72f741bd43019fda00e416740c1860a09d4843808b060209d41b582a30172419c32990c91e8e09d4151836b158e194c05c906714ea0d14866834f0172419c13a836b054603bc0718b13040a1a5457190290182305a866c62b13b5432646e8a75219a432458950cd868a1a5481488fea19318ac47f4a7592f22644848833f06b20e04589869481170c0404587db0fbe09d41b582a311fe06e41a78a751ea23db2859c275068e3ca2083ca3d0c1a28da080c10708360402853c07111913e6612180a71f3142464bc908d8c562642833c29d053225e282cc565018e0a0a0bac17520f907d60a381f505a940fe56f861aa0731f7c315881a902f1f6c3158816a01b425c1b0903e9fdb0b3c5d581fa9edb0a8c2d885ad15513d463058f6c9e7f05d40b7802084eb0c1413a4cc7984630541088c12973300140734b39800e01fa58fc62b12b9299e0638b1e8d970d3c5cc4689867a0e020cac6770cde06521b3cac7069e06e47638a6714fe1a2213ac3670c5e09d2344cb391f910d9e1b382750c521a241478cc71ea2278404586cb13ea3cfc8484f5184ea0d9c7a88688955f0db455747f98ff21ff40104faf97564034167468986ce02e44c8835f04ea18a431e8b290d12)))) (q (q (ReplayFast.packedGroup 6 0x7cc5e78a3317522a245d88511061a13e2519c069009200940f98bcf002a182c30481e3143a1444225c54509f107ce034805d004a298477e8a3303e6016402d844b010e0cac1988a8d07aa2a3c0d582ea889707cc034802514c2201477e8a33010e0e8c195805d00b60cc420c841d179614b457e81a9089507ce0248069004a29844028efd1466021c02c8ba9151207cc5d8830d8a5a0c32519c3350646412a186c41b176d01ae20b8a98804b012419a832300d6021c0878af1061a0f445768a61004a098a350c6a114c10c36024806900b2017402d80150656182c304833103c628cc1868a9294672bc4305860903c62bf428884f90a5a1074582406b865601a402d805d002a012430586090662078c03581f317620c3628884f90a5e0bd20f9c06900b6012402e832b066206a45be81ab03e506a617b82ea80d701a402e806b07b60f4422582f704360c8c1988b41166e06a4186444b86460cc40f981ab03522de4186c44b05a507ce02484af17462e0c8018391146501ae034805b00ba01ac57e852f06560cc417a406b86560cd4034805900ba09fc03d80150c1618240f184f90a2207cc5b1830d106d01a601c8049066a0c8c0428069073613940fd81fd147a2934131806b1746161c5e98bb1079e2e6a035c08506460cc403585ed15fa2f5c1cd8aec947b0c8c1988a0b179e01ac2f68bb1143b2e6c1e68bc680d300e40418085066a12cc191833100d2291459f8a1d147a3f4a59fc4b3066a00e40418069148a005c042804906460cc40f18a0b1f1606ac59f80a11f5e07da59fc039010a01242598335010601a45228a0b03563d6c195809501ae080c7e08b3f15da0f345784b3f96b62e041098b3e948b2934086809480d300e40428331095e078c0108069143a29341018f4702c204a250ec039010a01242578a0b1fa628748014a0b941629145d683cd178529161f083cf1751282e5c78b9307aa2e5a101c335064607dc0fe851704c501a67ad8f8b025101260248aed040601a46d583350646282a51ec44b00d5282e530904b1df9080e0248ccb04062e6c340cccb03c6147465084dd968a08545b14203809208bc10e82031ec22cda101c1e30a3a3284598406983c60124513851d00ab328450d8ccb146a085c50f4049873a182c259833709520cac19881e3009232846dc805500d20bd202ac05507d6078c0248ca107ce0f8c101860b073a12a425983371b7228c41958331078a0bd2101c1e3073a328419a84b3066212bc01c8dab03f6080c7ad8f8b025200840508095021a2d6c10b8b3e84072d7c10b8b4080d73e2c0d582d2809301541f383eb0a36145c26f84ff072e0cac19882d91fca0124034806b00be286c5188a37147a282c29289831476152c138820314821794175420383c2166426e86810405041e0838a44823b0e7419a84b30646078c5388085012a098c010816303ed01566658afc80070784157808502fe0e5c19a84b3021a043c5498a65012a01540108f47023a000c5564ccb83c614446234ca18c1618241ce8ca0993f0f4424146a1808e0cd419186a09307182c19a832b0c0e14d4807827f0aed1a86350898304c532762fb8594988f182c304839d21b1310e1ef83eb171d2fb63158df897072e0c1ed8b7c97b30cc419582ea97af0f445784bcf979e0f5c1f18b8e979f2ea41e88b9297472e8c1e883db172d2e8e5d683e7171d2c5e0cd8f3a900b182c30481e30736147427c45018a020e92398cbb117360f4c51a469189fe13f45d144298d2210a2375c05d18851b9635a86f48a33146475c430f8c7a0c3c7d946e1998e08a410e8d228d9300dc39841ef8ac21642071c62b01c500be017850703dd1ace359845f09b6122c2d486eb0d91170602d80371ef911de5e785c118f911c623b903c880f151c2eb852f0bc2176c203800d000a002c238804500761b946e882090dc22a442c38581048a0fdc2a8911b1e191b962ed9129080e11c401d85e3008e1afa370c6e10dca3a541ec8e9e8dcb0f741f78e8e8dc3324464583d518f91afe75f8219041a30ea2cbcccb1d1e39ac1f08e9488e3101c89485e10bb611c401c85971ba22f6410f86be8b2f101c23880390bc2001489485db0b2e2f5c5ec46bf9c7638ac1e78e228b2f14bc77a44718a5e101c00285e10bb62f3c3708ef50b81101e2a3852f0bb6178440284070bae44a42cb86e108e2170673583e91d2911c62e7903c880f176c2f0852f0bae151c89488050b2e101c6488e951fee086470244078a8e0edc2ed85e10a5e175c89488050b2e1b841f78471080e3a3c7188ff7042a37f2238c547076e44a42ed86e50b020ff4238822b1c5511c62a3852f207a19a42e0847108ee1afa372c22b1c611b862ed8c7d0bb63fdc6239129042631522cbcbcf0736372c1ea83dd193e322c7ff89830b022fb464d8c55193a094c280854b0aae1b84372821f1876078c86481fb055e0d342d482630b2e2c5a6e5cc91045638ea5e7cbcf19220f4c73f4bcf879e0f7463748058bc2176c4028bcf1b22333e1e78d6e9997332c73f83cd1d3d332e1de83d522492f666e58dda97af083410f8df71bd120164028bcf8bb635fc2e786d0909708346f648058bb6178489488051c762f5c5ec8213043e38147ed8dda900b0f5442585db179e2f448948ccf1a5620146658dfc999f087c7184ccb8426) (q (ReplayFast.packedGroup 6 0x84098838280d31a9436d8fb8800700b40128af50006154c08e8069020e2ec45cd8a350a062b945388a0d04e1041e6658a2b2026160408381dd176d01a608e8af5000600b40d98bb104ce01a45dd860d0bea2efa133c02d16fa00b41158b56836704746658b63042a3d845a2411d823a099c0d9428980b60e9a0d9c02d15e209c40d98a3a84e33dcc5824267823a2bd4001802d04ce2edc1388069177618342c18bbe84e300b41188b7c84cf3d8410dc22f0711047608e8ae480d3182428d82cd00d1077601c8565004a0cd4254832b0dd62c440418b3b15120a2402d827110ae07740678928823b2bd400185530092086c01c805f1b560434083811d223a07ea10dc21b045e289a10dc51f074901260168af0800700b40128003171e2ecc28b8b570b0e2ec410d8a2b007207f4157822d16fa0e441628bbb00922a9a10dc587176206961178b568007078c1ce8ccb034a2e6c5ed851719422d8c5a28215146a00e402f8dab000607f20d9cf61130506967b08ae5042e2b82034c5f104cd012627f84830c961a9426d8fb4805b01a4024830d004a182c30481e3043600b428880578a5a1f9427c402d843600b402b825b14ca10640d28a4880af00b410d805716c6299420c8a930cce2d1410a8a3502120b0a02bc21b005a069420c8523004a2a541328a81045a2a1417182e1153629cc7de8056834b199c07e803f03662cc411781a5143506ce01f821d042e287c0d2c0590212020a07eca59042e2952016c1b3083200b410d8025058e2d8c07e81a51526199c5a241a58366009410a8213146a2e141c881a5085109965498a81042e29f210dc1b300920c34012860b03c6105c10d8be704b6145c2b18a6d04ca2f7c163c5231f6d099630487e50a8a41e210dc41703660094281821b1476014401383a90d5a1a9432d86db04ca2dac07f822b042a01e45c48b4b1ff60b84558818115ad09965ef85231f71086e2a9841700920c342c78039066a0c8c80990c908322a64131821980b200e40848f2d1d8e43da0d9c0491726086c5cd8219173a15e40d9421980922e4c0d982190aa6086c5cd85110c160cd4304832303c614b427c800d03f6098c10d8b9b0a22078c304860b0a5a13e400681fd03f6199c59b84b500920c3419a8b53042a289c08490f71d8e099210cc04904322e4a10dc0491726105c20c8ba1150e199c1e0421988322a1a0d9c4171741069627f850517c101a657a8049834a121c02480250c1201a410d8b9b146a01441c5851b059a369455685b50962063c16381b30c8e2e145f1821905d22d121c5c04904362e6c0348a35034a00945f08a6b0d461aa478e8ef91ee244ac5f18ad305d2137210dc06904360e2c5134267858e36942da421b8a460e92034c04900d20b341c88afd04ce086c551822d1541099e024806907221c2a10dc02500922bf4291826680d3012457e86910a46069401286e500d2152c10d8b35045a2cc210dc21b042e2d422a5c54b157a085c560454b80723f721e0cb37042e2d4a034c1a50d22121c2578451078201a422f84a9077a121c257847b004a27aa034c4a9077a069424384af08a21a441e0847b004a152c170806915b1152e0d284870d220f0402486008783148c0d2802505c60ba41e086f5158608b456043c18a46009435a41a5834a1d2c0d3cae9045a2b920d2c1a5161617940248bd30a462f4c5188b97004a12bc01c839108a22f541e08aab0cda0b140d390ec878313fc1e0438b845e2d4a0d2c72b07162bb40d2852907490f063558482874b009427f854303c31b6c35283a4834b012436c81a51fd217c42948399004a12bc5f08a350a0a166451986a31e3a0f0422d88c108ae080c28b82e117b62d140f086430a962f7c2c1860d17c9230646084a300e210c44394a338a0a00947b746d995fa009429484ff0a861b6478e8057156d0e2e0248bd30e560e2c518ca31045e2d7a395c72b15f1283654b8a648e571cac3a5c04915f91cae39584ff0a52012401285430db23c7402b823f1fd22ada395c0490e172e6c5bc822d16a50e2e01c8b9709fe14a401284af072211445ea85430db61b643528f1d193e015c5558acf058a2c5a101c0431ff1012602482030b12151428880250c161824191832b0c0e078c27c8a0d0e561fc486780710e960c441c587cb053a18ac5ba420384060cac024810b141a14cc19a858105021c2c5724a0d8a22182c19a86090646078c27c8587001a098c0fd470b94fe085457042038b022c1420e8a768093161c1018049146d080e288860b0c1200e480981070106151425a4107866a0c8c1014049944e140c024870b1482176c083470b877a009425484af0b6e041c2f98451146211ec034c45d13d501265138025059a17b45068a310bde175c5118a4108ba3b82012c06914663f4c8018025009207cc3858af114260f7457c4a33804a012450ecaf114260f4c576430d8966103c12d840c83e70c8c19884af0b66296c22a406980d22bf20d4cc4314560f4451340698092009457883df142500960248335064600e40348025219207dc7e981fd0a2e07cc5d88bcf174606a40438203821e098a0d4c05d00b60cac19881ab03522df20f9c0251fa600e4864806900b6017402481f30406043c0438aed07a20f3c5e981ab17b107ce5e78a1c804b01a402c8049004a0054305860903c6) (ReplayFast.packedGroup 6 0xe746b943c1873a0e6c1e084291c4d0f060068015068e020c1ce839b1c4e0f2c0868581199a107471b43a9873a35cc1cd83a9078210a671983d11c3d0f061d4839b08520f2c0068015068e020c5268587085e0f02214c3a9002a0d1c2148a4d0b0e32a2214c39b079738b41e68e1e87530ea41e5858708510f2e1cd8d8b07a2359a1d4c39b07960ea46c543cb87961604214c00d002a0d1c042839b08520f34185845e885334ac10f830b1cb10f2e1a3801507360ea41e5846d149a0984214446d8b2217d422f83cd1a56087c72c445f9b8e087c7264429801a00541a38083021a10a46eb841d198910a62148251049e32aa214c00d002a0d1c042839d077e44143d743cb801a00541a380830b1e374c7528a4d085e09441e0c2610f550ea61e882231b8d086e10d8e1e874f246c1ee83f307d2398a1d2c3cf07b6319a1c4d1171e050d1e1cd834707120f741cac3cf18350e2e1f38c7487130d1c1c4839d07360fa46b14389873a30721a3c39d07360c3e6b38d7307a63082161c39d07360b0a186c4171b3508fe186863b1b120e746bf830f00d608fc1cf83a104ca12dc25e87f10f1a106420b900c861f18ec587430d80d60b1e21587e4847f06e43b6406b873a0e6c11f82c700d615f457783cd04b50b1e1ce8af107a20f340008afc80d709b411f839f07420b1c03584c9096d01ae1ce830d000201aa163c39f0742132c25b426d847e0e746bf82c7079e096c6c8423f847e0e741cd8aed1ade358c57583d504da359a000c39d000235c42c48d7e80030c3c1ca8015001a0f4c1e783471b12364461484070bda368c6d085050b3216042c38083010a3d6c6ce8d99021a05fc6818cbf00a6118c0004347861e0f3c2f985891b010c3e1cd8d6f0b123592186c3e1079a35ca16ec39d07360b746b183d71ad10b761e683e31ae90b1e1ce839b1ade0f346bf42c587d63d8a161ce571ca20f4472e42bf868e0c3a12dc25b15e62bd41368d88847f09c411f839b09962bb45758ece84e30e6c6b2426d89923b3a133c73b01161f1a132c60709763b3a12dc4cd161a13342638b0f1d9d08fe1cd8d6e84370f4c71342199c72118c68742039fb6161c13041f385ba3b9a0f0c05d0cd9077624182b70dbd06ae1a59034834b12f4269406b80d6362c6c083d71ae504a60948cf908c235f2094c45f08ba340208ec419197901a61118068820f0c2c0d840fd893e1162035c06b1b060f6c6b8406b87da0f546ba406980aa089c70940559cb6087c71740498f2e034c3dc402d808e000c52590ca804b3f4c2d990028007000c0128af480071a840014025804a000c7e98a611dfa400c0248335064601540a2802c80ab0c8c19885b305a5012600190031dfa009428e8a61066a0c8c2578391040611540d5802da096021a012c003004a00b40248681000620145d8853316ae085459d4049805a00940d280031fa600b40f1851d19421504024402d8006009428e81e300aa28aa012c003100a14741cd860b0c1200942998b8b000629842128d0d1df900960018805005a0094530806b0a5a01a45ed406b804a000c530841717ce01a62b08efc805b15040018fd300920782012c425000620142a9802501fa01ac0168a2b004a03f40358a35143e041c012806b000614741cd860b0c122e2c034406b81fa000c5308553066a0c8c131880503ba01ac29b811d17622d5c10b8b3a823b01ac0018a610aa60cd419182630252201429b80fd08320992035c00314c2154c19a832304c60474035812980063f4c023839b066212bc0f18128823b000c5308553066a0c8c13181dd023a2eda0eec00314c236ac0598efc823b154c0018a61066a0c8c08e826282530164084808d1e5601fc77f8bc516aa04a208ec00314c23bf40598dab03b903f60018a610aa60cd41918263004a20147e98ccb0a5a03f47d590030166021c0a281f280d7106403540fd945601a620b8a3a80af080c22a404980de0cd419b832b047e08bc15f40258aa610940018805004a332c016c5350b1d00960128b05082e2bc2012c003100a14dc2968024800701247b080030092332c012c21b09b9000e0018425061a00b401283350646078c0348511199628ac01c9013219204741318057176e086407e40578c16182402b411d805a332c2888003084a0c34012860b0c12181c0f185790b0a2edc5df87e509f214bc4718bbc80d301a402440fd88362a22034c1e300d2047407e8a370a2e32840f0ca1f020f085c50d40fd81fa2c041ce860b0c12078c28b8ca109f214d45b58217169503f60f180fd173a145c65083c081fb009428f800309fe150c36d86a51e32017c01c839d084a0c340f1810704b6145c65080fc820f0c8c534810708362a5208ec069073a000c212830d004a182c19a86090656078c5ed8517194213e45b18b450a6a2f7c140826d134101a608e8afd15da00e4195833100d2017c23680851eb606ac177406980d2017c0f18ca10a3614f41e58edf095212bc17087a880d3000c27d8553073a109418680250c16182425781e30b1e14d427c851b03c22cc45a6826708a2140403486a709b21b0c2ca863d0aae0a5c4ea426780be12bc7c5845713c50786292821700d22dba0d9c1ab010901a60348500823b009451a8a2709f604740f08fb8823b28d4292852114362904171823e820f04240468f2d00fe))) (q (q (ReplayFast.packedGroup 6 0x6006800084db0ccc75a8f1280d30c0c7f3401f853a0c5200dc29b0d11005606e90be801b1a840008069058e003400a801b098e12f4072801e80d300341e586d900d21fa2101c709066503e619d82fb06fd01ae1828b12801b00041368203093603e43eb826d040601ac2c184c705ba17e41ce8015001a0e6c04284cb0aae0f941e68c1c8b0701ac314907e84db0004163849b0fd108fe25d861e803f09b400f823e895312a426a454b86ca3b72297c0af04b913ce1a4904881f303e400044ed8696412225ac361144910fe0388299005110667e7820f045238221e5c015001a02021e0c6d50782087c111820b1bdd0f06355820d1bd50e3e31e843e847f08fc6c2841d197109b600f823f082e106465d426586963f1a12dc63d0c8903e631f80f883530f5c1f88c6081f30b1c0d484c701f212841e080690ed908fe00f839d1ae232dc20d8d788353007c0d482c680d30e741cd8a1d00d23b3a07cc1b901f23b3c16384c7003e06a62c985f9011103e61a5832b071d007e27984ed000209941e5801f0c82189200fc00104da03e400f862909a9007e07c801f035215ec86187d0835303e400f8265037209b4767839d07362e945df8bd1079a1f2a07cc01f04ca06e41368ecf0d4606a43e5401f84ca06e41368ecf003e03e431584b50002099419181c707961b0c0018335001a006c2c1857b04be430c05f40f984ca00041e581b904da3b3c351823f0c5213540d487f0803f000413281b904da3b3c35183cb058e0e7400f8015073603e412d879f092a1fc40be88150352056c5668ac5079a2b221cfc63b09a9096e315823f847e000207cc33f0d46000413283cb058e15943ae87430c560d6c84b870f0e2219ec32a839f0e2e096c06080f907010e7e3518265000210c41cf874e84db1b6c00084b90d46007c00a84bd02fa0b1c263839d073609b436f878b0e8e14bc0ad8d171a360f8c3e8854b1a391b7e00082c704da131c13283cb0dbe20042a582dc8dbf0004136862b00d509b6000826507961f2c13687f08db7000425c8265079620543ec826d8c5608fa0d4c001073a0054006839b0b0210c404081a884cb1b6c3b980010856430c2a9826f04ca15ec3b487850c5609b236dc773000210ac861857b20451b6624d82c68d87000427984ed205e15da261c4bb0c6a130a35acda71b66085461746ab9bc6084470b46a380021a8625082c68d2318f40d5468195f6370a325c34b2085191e1a586292085190e6de8ddf042e36c2312c1ab0aed115e063900c873f0e7c1cd845680d30e741cd8068835306a439845e980060cd4191825e8bb3370c75b90d285bb0b741ce839b1aca35c41e88d8285870d44161459787be318a2bec5f30bc228822abc39d073635c46b283d3183d152e1cf839b0b0215e42064543852a32c21d0c373074101a65378a1080ab01a402a452f8fb20efc3e545259bc239141058e0c8a430d2c7c2450186ba43ba22fc0031fa90b0e0578ed084cf07b414b8db28003117c280873b0eb201c421487df053a099c17c833f058614841bd86990cde066424380008a031dfc006801f0036005428087f88a4718bc2e9452186ae0d6c1ac87bd103628a43cd400180021fb228fc28d0472034c59e4501873e0e6c21784578162103a214c3091e710e862ba828485871dfc404812b1bb21f7c214854108be1d6400f801507360e8400d850108ae147c24885f10bb217a43f687c710220bec161903914421e6c0be8a1502b61ef407680d3195910a6290800d08be005404084288a4304ac3bf90a10ff9147e1cd83a1222910a621488088a3702c40e4442982560e841cd84570a02146c22f875902560e6c1d0818d0852202422b87ed0bda0e741cd85f11c9d146e2f68c228a030e6c1d0845289ff0a8c1b78a2e89f70f4c611445f88be127c40444e59b7636bc10a8c3889bb0efc6bf44d986c60baa136c26d0ed912d65878b0d1d9d117e163842984061fb2135c36f04d50f2e0dc8264858f18ec10182c709ad0d1e111820b1bfd086610c8e268407080c1a3863d209e0f0600a800d0109080e00087df04060d1c00a800d0862020a138c3651565080e1018429073a136410183d504e100061e08629040612d41ea845f09ba00041e544dd840612d41ed845f07820e6c2c48d6889b30e6c6b144b58736117c1ce8d6288bf0f043148203079e0f9c1f0839d000235d21e0c203078212d426c845e89b70de46a444cb9aaa0de46a344b5899612d226cc347002a19b40068083073617bc21884591011132e1f383cf073a35d225ac39d073635a41ed8d6288bf117c101839d1afe0e6c66744b1999e35fa22fc203073a117c6ab839b08db0f3c6aa445f86f20e6c22f83cf1a8d117e1ce8d488783080c1e08429873a0f3c1f08d7087830e741cd859704060f2c1e08015068e0e6c33685ef08b2135c40443c187820de470d83d51c390f2e1ce839b0796398c1f68e5e87970f6c1ea8e6e87830e741cd912707aa39221d4c3712175080e1e584e5001a0ea40fe8015068e02142148311078207ec001808308be293408685810046080c23682131ab511b6701841d1991117e0068015068e02141d483c109ca07f4276831108be0f34001839d0736189472c8fd5042637ea22fc4e5001a13b4001801507362e547268fd5042637ca214c39b1ace0f2c1e88d8a8797) (ReplayFast.packedGroup 6 0x87c1108c151a720c4c042425983c6079478d800b0026348c6978d25042a1614609904f0109077e0f381e906922a2c0ef833881e334fc1078c24817b039405e800b003a09640788dd90156054a078c0e504b202f4005801d029a0c3c0788750861f18fc273800b093640cc26b84a5085a0edc22940f1803a002c0a684e709ee16d43f3800b002601dc04280f084b3039405e84e70016004c00e84f7061e0d2c0a68259093616d404087e701e21cfc039871884b3039431f81a501ca02f41848258861f039431f904285670d2400581e703c600642ad8a8a81cb0394159872501561f4a159c0bd0016007418782b302a6136485087f289b30acc072873285671364187833f01ca02f424d908901561c5439e82b305f618ac86985830d2a1cd425c8a5e89b3039439180ab0f810c3e3ba80e501561c62159c00b003a02f4159849b02a612543998383064613dc00e8441037213d400c90a10f2212f481242b3a0a61c6c073c63b03490396273800b017a039c24d801d02a613dc2da80ef002602043f380f100e60392078c1e31e9a1f02073c0ef0016004c040863b09ea13bc27384f709ae10ac471874701ce1d243e4829d1db5039e159830e81cb02f43a840bf8bde18c205ec0bf0942136431484d701ce03bc00580130032069421580e5010602f407840bf81ce03bc009801909b218a425081a501ca135c0f2800b03c610ac04186310b0e03c405f83511515136631d84d88c631b846638d3d041e34b226cc1e503c634d46a1820b1aa511de0678cbe88db07940f4870481cf039c83886d70e49039e83880e685d71e7c78f40e785d61c6c236862b0e7a039c7d8446d85d61c6c25e84a109ce002c009863b20621c9c04183b911c611da175c33f09420bac83884d921a60c2c23644d985f21c8a175c6950ce61c2426c907105ee0d640f281e9039e056417582f106de16dc460873c89b31a5433984a1061641c42368d610c621ccc38c873d027e2b440ba446d9ab6139c005862909ae10ac4718d570e4e0edc236425983ca004c00e81e906c609640f281e909b1238e27780131de923063158a5681cf004c00c8a2901cd06560ad819490ab34246838dcc908705b47bf481b897e436a402c00b003a07a40f182d1059e16cc0a747fd8ffa201240ac359194520462ba828090132dc418a425984b20bb23c0c26b0f0120160f281e31003349c69c820b1a891ff60f281e3108634da3fcc6db1f611fc63f88c0d1a2a063466a47f18fe22ffc0c38ce88fe3060c0c08c5a8d470a14351827e8fdb022c43a47e9874a31823f2c00f000a02f23efc97d039d1f66151907c83af003c00281d685a70a8c18182d28faf12f43a747d186b20a545b98b908f970dc43734421884e0efc21047c786e203740ea47c386e21e5a3dec1590aca34ea3d7c28d1e3d1eb631884a12129075e25e86e501b2075a000c0d500011eae00b80110e751ea611e8ee904fe3b44163825c8ce30c440d84623897618e41b4862283330664338837e8f4b0a54552479f84061a52242c62b09091e6e14d90288c3f12fc30f4797897a1b9c00081d8832b0d640ca81ce8f1b1eb40f687c28f17173c0b68fde8f0b023401e80008eff3aec18d81c68ee713a418282a309d6137c2ac476d94c20a9420a476980ca3bda07bcd87197a03dc613475d882a07fc695475989723e3a3a7c42d09a91d2e0b0816b079500060008ebc8e8f000488447438002444239dc00119811cc60008b1a8e57000442a47178002249a385c0011e8d1bde0008b768b5700042d546eb80023cfa372c00117891b7e0008f6c8db700045ac46d980022cb236ac00116b916fe00085be8d93000478746c380022972355c00114a51a8e0008a468c4b000483c455980022aa227cc001150512ce0008a90895f00042ac445580023baa050c00101410eae00083aa88a300047d1444b800213e2010c0010041103677a84e907f50e560868b10856f0c1478142b580863f5a159c2b3072a3072159c3e907ba358a129c44d033e3f120d3c03b0769030e0618625034d030e57e8b0f018617cc587862504a6179c25782b70a1e11441598b5f056a287c5a983e913750ace00182b31446087c50b42b78bb60cac19882b703ca0bb215bc0010c12182c22542b3800608841158b1884a7000c191833104a5030e57e8625161e000c19183310186094e2f382d081872c3c3128afd056e17cc02d85e7064612bc061850f00763eac1dc84550336020471a8f488187000419186090566000c3058335096616142c485470a8a097c20686a30b8213e412983830032030a15bcb0f0c4a176c15b42b38be60abc2f382b3006e0c8c25785db056e016c0cd81211e9202040a98e351f56114215ac00316a22c5415a8b6e856f0cc419582ee8567000c1598b1916560adc54f46a392da1e946238a0a85670acc15a82b91545094e0018253162a296412a8b668d4301747c546258c4a2b92104c05d09be0822129c0030d42094c59346a184a2093c53446258c4a2bf4111800315b918962fa8b0e84a7094c528458385f617622abc435091e1142242cae71d6e2c7213ec00106d608f41518ecb173e06fc1908ab90042258413e43cb8002028c883439d800202a437b439b99ea30640c08cd885bb00043648021013e0532163c0010a2e291a011c001090a008a006c0091eb1)) (q (ReplayFast.packedGroup 6 0x199c6a88d9b0f0e361c2c38d971eee1b8c77d83ac8067017401a8a4d006604247d24033997a00d402e8d8701ee1e046808053005a35b458486df1a66142402e802719c60ef41e6810d1b1e06cc019410d825219aa019cb090dbe00cc69940f796121b7c69982e10067357c10f8d50804f07940168b091616047422d810d004e309c350805d006e1b446c7862706d604a4090819b05121a4c173802107563aec12184a5094e0ce404a81c105ba0b2c78a4027821a361c0168d6d161201bc01383e50a7a340402680331a663fec15a82cd1abe018c6cf818701ee141403c8f5d0cb100ce0868d87044a00cc6af441d883a32f2086c48b1b1e17b46cf85871b2e17cc086448b8916309c08e845b0df204a429ec2e10a79122e08e845b0d421b446c785c10251047608e86b3005a35b41708d010e7e1aa477c85f91b1e0fa40c4848a8e7f00b46b685f90bde363c5358d9e8d670784613448d8bde367a019c02d1ada0f9401982e11a0217e42f78d8f1b3e0624246411d823a16ce29e8c26823b170402e862706d63f9c177803703ca017415480210c4e2c2436f8d330d42363c0168d6d1f4a035c3b1811d077a0f3c24089bd03da25fa29ecd5f0456354228ec0451f51117e22f8d5e845f08bc6a844fd8f5634ca086c60d1b45015e3d58d40805b00b46a840479ec23502016c10d1b2a1f0469980470b6600b465e805900ae111e11687b680af04342d987c11a6614740239003088e015c78281fc888f1f0469990030a7a35f40868d951b1e0f6c0168cbd0b66016428e8047088e367c27e86011fba07f40428d01055e05fc359453d8b6604346ca815d0a7a1cfa2d9c5b3184d00b60168d330f8304341118d9488bf0b84680411d9ec235f2016c51d008e2c242d98c270f820174016811d08bd1f060868d950e7f085c6a045b3821a08bc6ca411d9afa14dc20e410d9aa204346be83c7184e3fdc2d9410d821a32f408e873f1b0d0476086811c8e7f160420ec41d1b350436086805900c6309c186cd41042a3542086c30d1a66011c0868d8f1aa22c2439f8d41042608543e047cd8426357a3e0cc270f6f06cc6af410d9aa20c34699810d184e2c2439f85b3842a3502086c487008e02142888b1120060c441e38d7d021a366c2bf85b30bfd0c366a8830d1b0e0884613803b07290c363d58d411aa2088461383c70cce0c346be47b38442309a3d4c7a91abd1eae1058d508f5317e46c747918bda367a3c5c5871b2d043620b841d1b0e043465e4787882e1e063348d7c8ef7170c15582ee8eeb001477b454f811e0ffc2a744078bfe101c302476f88563cf23b5c435218d1d9e1db83b907fa110c25b40578722015a3b2c1bd01420c8220acfd30829015602a8d2a8ec70dac18e82a9055602843d4475f82b234ea38fc78b1ec21c7a3acc62f093e2ed418585c90ada15c42d585fe8db30c1436c4743947e41722c1c33b0b050ad600182b4875b00c41d643a587ba0e92162c3e305891cfe0018ffc8e5b000c7eb471f8616210a144c0370511190e2478758801300243d544ff860a13fa017c2b9005d0c9e19386428dbf000c7ed45118a2242ca1a0c1e51941095e1a082568ab30dac2ac46d986d61b7a36ac34f0e851b2618286c88c8b0d7c7604643866a1b522dfc62f0b7d152e15585a089ef409c34a44ef827e2c0a000cf6500023ec2158c23d0561139e0f481e50c850d2615481611e810ace320864484e302cc77741df8e3e13cc38f81df15160d44071827083bf077c38f84ef0ac21d7c3db82950e5909c654583510ecd077e273871f03ca079c0f182b309ee152c0ef834904e217a412e857b0e7d13de0f181e70a5e1d9a159c71f03ca079c00981e309ee152c0ef834904e217a412e8f2b056615ec32244f789ce13be38f81e703c61d9c1a8825d01761f3203fc4ef0016004c03f871489df0794005801303c6084c10f822b00fe30aa273c71f09de139c0f281e709ee07a407181b906a22a2c1b582810db215ec587475f83ce078c3a8c0e30a5f0d44297471f817e1e9c39a82910e3e1e841c383650f0e1ecc3a4c36b0e8d1c1638290d28e8f07940f3828104fe159422b473f83ca350c0f18d350212083c61444d983ca136439f8ded0422390239fc20b0446382238ac1e503c61ad41058221187d0d960f281e70e29077e1b281de8e6b0a7414c87a68e6711048124727888611aa391c36b05e91c6e06788088e330c2c80e471586e62042321d0f506160bb216bc805001600740f481e3093617c416b40e58976428a071c6430ef60ddc0f280e50ede1e0431d87d70ebe0ddc072862b01c609b43b240e383ca038c382c6950ce61c2429240e3867e079486982f706d6038a321c6430e320a7439f87190016004c3b5808100e6305a370c63b149d190e1bb81e30ef6039472a87748ab70a341bd45258182416484b44e5992234840c08cf2899f12e424784ce870f07940f383710ab509660f281e31b7a212c70c40bf86c602fa128c5650b2102fe05f82510026002c04242519e72411c1c3904e81e307940f18524817f096431e904701120d2c12881e503c602fc07842518ec618340f18d5304a234d2078c0f109c9156e06e827e89eb36a410b8dd289b307940f18642861f31241078de284b30794005801304b20c3c69b87fd041e0c4c0428c16861f079400580130416) (ReplayFast.packedGroup 6 0x8fe31a83c3207a08fa1cecc911cfe020474a43958912055a1c8c62b01f10e1e1ac82cc83cb0d441c280a5070602d40f243659eaa11f42e582d8859b033c166435f8ef2055c3a0423f8ae208fa1a3c397073201cc1fa430f8c760b3a186c793090e0c342508752861b055c24a8802810300ec02f808082af09f40ab8dc285cb1dd41da42df81a60b3216ec2a3155d0b5e3ce82b30f050b3e25e84d4859b0e6476181d0859719dc327827c856b1a543cd427d8732056c2334259868e13d201fc23d063a0aa412f8ed1007e004a12ad1171e2d08be0d28fbb012908b609881a4845712f408681d8842f1fb44df403382124132005c00b006500c600580308427002c3b2420f80161d62000c00b000107a6005878483af002c0eb41e780161d2a0f2c00b0f85078e005879683c3002c3fc41df80161dca0eec00b04f90696005839c8347002c1e5419d8016311a0cdc00b0da90536005870a825f002c37b4129801616aa086c00b0dd503ee00586e481eb002c36c40f180161b6a071c00b0b7d02fe00586c8817b002c36140a180161aaa04ec00b0c49020e005855880ff002c27c4053801612ca024c00b0d5d011e00584ae8043002c22a401d8016028200cc00b0895004e010800b802600640054013803a004c3fe401d88da07940f183c10bb6002a009c00b0c52077c0098247017d004e005862900261ed400586290516077a00cc1e503c617d478d4013852e077a005c00b214e02fa005c1e503c6012400580130032084c10f8db0803307940f18dc5041637c2009c01303ca078c0058049003200743a280830f92011c03b8213043e30aa00ec0490016004c838801903ce078c392873500fe02f47638eb1069a15845a4401983ca078c1bc88008027012400982970522077c07d87b88027002c02481e503d203d40ef829905161c943da846d1e8200641c38012803307940f1809d0782068c2eb84070f91004e3c4800b03ca004c00e81e901f60dac7a0874702fa174c3f0400b809203c4005805301f6077c14c872506ca0e1c3f087490f11002e078804903ca078c14e829703be03ec05e80e300160064218810d1e350066315873c8017002c0f380130032181c1b9871681f70d9440b40f18092079c0f180f1053a0a5c14887a10ea21c82078c7b50616012414581df01ea079c149872503c60a2c3d3852f017a10c41a682d709ad01263fe804900a70c1405e40498ffa014c07881e50026078c00c866d160e205c1b280ed00921bb2041c00b00260214838808280a7014c12c80f501e2014c0f281e30782002c00e84bd023e40c40a780fb0349047e25e908280a7014c0f281e9060a2d841b680bd05ea205c2f184d880a703c40f2800b003a078c0ce8b61060a0b7c1728179029a02f440b8b751b7a13645838e4700a617e4368878d1c76117471540f181e203d405e8305017a07940f481e307820b3c16a831b0bae0bb2078c1e50016004c0f18ce71b7a136412c8b070bde178c0788e470572141c2cc85a90de219340428fdd02fe344408f812e823b0d7c76240f5902e0dbc07a410d902e17e426b40ff9b5a03fc703820f192503fe1148211188903ee0058013003202f42f685f90e7503de1a78e3481eb174c2e48b6109cd027635f8df11b8a083c62f407988323f3c6d8821d1bbd015e25c84950dc1014e0dc83511da5014623584b6809b12f4215839e809710d4247847e808f07940f186b50e2a0c3a019c5ab00631154803402d8b2615342ca402b8c7640da013cd51004e36540168d6d00560fac61383d11afa017c1f380331b1d00ae0138d95005608bc613402b804e36540158d3304463542015c0310056350402e80271b2a00b401c8d51045a111c6af8d8f07223f740f0812908b212044f540338446111c01c8d32806300ac023402f8552427a015c0271b2a085c6a84027804e350427e80331b1e17e40178c270066363c7f48d010096338c08f802d1ada00c40158d5f030607743c8404b805e309c0198d8f1fd2009c0254033804e35040178c27078e35f42958511055e00ac0168d6d0066016c68086f50d6219947c18ce300973fec1784033805e309c2888039004e350404283110f9a3542015c02f184e00b46b6802b1b1e0f3c1e38d7c805700bc613802b1a6600e40198d7d00be14c47788084806700bc613802b1a6600e40168d6d079a361c2c08395083900be013830c8057015c013cd51004e34cc01587b2804f009c0158c271612354407d80f5194e32f401f80630e59009e017802b184e00b46b6802719c600c46a8804d197a012c01986ad0cb601e411583e90f5100ce019878b004e338c0168d6d0a060eb2026c02f0056309c0168d6d004e338c0188ff31afa0f4c02880790cb21a940158c270e7e08ac6af40339b0e00ac02680330b6501366c38c2701fe3542019c02b184e0b84680804d005a35b41f2802f004e338c01880790cb21a94241848c805f00ac613802719c606340c0845e805700b46b6802719c600c458486df1a6600cc6538053197a00bc6a88cbd194e361c0168d6d049e027408b865d043e1a9c6af802b1f2a0f846c7402f805a35b401885871b2e09546a8809d005e197c6be86e31ee63ddc6cd402f84aa00b46b6803114f202741e7865f1b1e19fc2f6802f1b3d014e0198ca7005a35b458486df1a66142402e802719c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae44184c3110a20b4035862b0c8e21b20f5c351070a0e0c05a80a506da078a035c06b107e220c026887883c3126c37040a784fa029c07d41d186b60cf4199828d1d5d01ae03584c3110506ae1468b6880d72214035826d10b501ae03581ab109e20b4348829710d906ae44281d110ca0d0c41681ab10da08f41b0836b21c21a5417c837e835706ac44141d1905a06e405f406b910a01ac0e881e10c76220a0f0c86510da220c1b0833b07021a54384861b0ce6030443c841b085636220d5c64103550746348882c80d7221415f886d20521a541b582a300d5052e2fe85470a960062055c1290bfa151c21b801881030e4c75d406f8156201c055877d0102052c3cc806f090e07443ab81c5063a0c6c854815f0ff643ac05380b701f60b2a0e8c0ab00de07840e8880e83c302ac0a5879900de121c3b541c182d602da0a5c0ab0ff60204055877d0296428439c414b81561df40a5875714c61f741e387ea829702ac040877d16061ec404587c502961f740e080ab059a0b7c0f087ba838302ac21387ea82970bec40a408181561df40378399027e04e43ab814b0382020440c8fb10f3207ac39c80cf196e0c1c05b805f0fd601cc5f741eb81561df405887fa838307040f480bd00ca016467c81891839020605581eb0f321df40a5813f060e02ac3be8397073202c439c80cf061e32d465b8425010229d20f5c0ab0efa052c0e08149027207ac15e90b5016e1fea15ec0ab0732031c07884190f7507ae05586290c56410c3ee414b81561df40a58ee30fb907860558361103218cc842414b81561df40a4813902960d6c1ac835710321e640f087ba829702ac037848702961e640f5876b101d07ae055877d027e1d5c03781d189121faa0a5c0ab0efa04fc3ab87fb02961f1417d83430256074431588190c1e421c3dd8f130cea19cc3458695057a0dec0f58295051a1ce413887b083a302ac3be813f0eae1fec0a587c505f60d0c037848701f2160c34a880f0ce63c4c3dd8af70fbe074439c8159018e10bc7bd8f99022a017c01040b7814e02dc009400186ea0002117c1c521520c7418d80a9013e08ba0b2d0a1016243ac0988164818b0c2c0db406f883a101c06284ed0156203c3ee806f21821e62037c0ab101e01bc1af8695067e0d6c3158381015609b43dd87fb01560ac414b87b086bf18ac17b80ab0ce63c4c81387ba80df02ac860879906be1f74315910b067e1a5434d903f0ff619cc35c80c1018e02ac1cb8399019e106c39c842f0162045403783f50fd50d7e05583bd06be1ce21dec0ab21821e641b080ab077a1faa211c4350922431a20ec0c5083a02ac291880e883f0a54329441d8156206220cc56b06661af421140c5818a101e055877c818b0314183438d82c205ac0d2422f82be0e4c07d81d4818b0314055822f1472201a0b2c1c706360e4c0ea877f02ca0e3407d439381b20354009422f845e031216bc13f038a43ac16b422f81561ce41c98799100e02ac1178a6309de1f743d8839d85360d645ee8688872702ac8758807027e071416bd0a9063a029c0af80fb00260c6c24f82cb9daa075213ec37101e20752117c0ab0c520b5c3ee862b1032083c40340c5815603143ab41cd818e108a0abc0d906da075475d816f094e0694117830c81b3036485a40c581561df440382cb103203143cc815702b609f43ee86c70cfa0d7c39c80cf03990d7e1a580ab1c6a1fea186c02103850b2e055830d05961e62186c0ab060e0db41af87392142052409c830d03aa3aec85a810d071b129c117430d81b20c321afc0ab158e1f1427687dd06da0bec1ad83071d561ec41cc8a430d2a1aec360846702b207540638baf0fd50c1e05587fa818b18bc0628565144216dc1cc84650d8a19445e0842285af0d2c18340ab8156101c1ce82d706be1e0c25d903286bf0e74261880a85af0e741a5835f05ae202c311863906d242542f2838c85af18fc531834b0732126c84a84d705ae1d6c3f78425091209f43628651083e034c81a87be86bf376477181b9073a0d7c40988030c0e12ec1c986391ed242542a78444873b02ac1ce84078faa02ac24d863b09ae10ac3e7439d8c7e0e7425e82b320621dda1cec63f073a192c3b0439d8c7e0e741d68ddd0eed0eb631f864a873b10941b082cd086210ac39742cb86c20b2c512435f892a0d7a1cac42b09a90b7e1ae82de870f425c20d80c086bf0d7c25c80ab0dc21f3a1afc63f0972134a187c36105990c3606a80212141012e25c804a81570c34838830d070e0e5421884d1061e0d7c0558792872b01343b8830f861e414c24d8752861f0c3c1c3c48720a50c3e055843109a20c3c1c387f702ae1e3a1c3c4310162428431d8347a15a1d3a187c431061d0c361a3830d09361fd2186c04d068e126c18640eb808203aa1a3c3470c760e1c21584d6870f1cbc3a687e30c76047c1e3878e868f0e1c25e86e1068e1fdc3b587f4868f12f4370872f0fc601cc31d817f09120e7426b8425068e0dd431587fe870f0e1c394872f0e3a1b8425c83950e6d0e1e1c3876f0fc50e1e0bf8073084e0e1c3c7842b0dc20eb425c84890f290e761cb839907390eb61cb839907590f2e06184b6878f0d641dec42705990d1e1cc8489068e1adc35d86c1083e299c23343ad98fe3a0c0408e6c87570f0c77b84df000a0eda1cfc3b70aad) (q (ReplayFast.packedGroup 6 0x3c9a0fec1b906a208f405780bf0a5e09740e4804303f912be0a481398272035c06d801285870dac0dc8351047a02bc161831504ba1a8a246c36b05064314102802089170c140ee411d81a6047211dc28b047510f67b0843c859314dc5c342c185920b020d9c05d036500ce02c803283bf0dac0ef448386b21f7a0eec34d03b911fe1ab835b06b224ca23ec33d0f5d11ee88c899e871f177c2fb8480804708f401142bd871e17f2011c205057a008c19c42bd8556081c15e446d8a163fb221dcf790aa1096621d8258805f05cc01742598ba2152a108c2591b6e37a41088e3288cf033c068893288cb3fd423d4193830e2fe20c8c19317f230640c88c20824706f4091445f8fca413222ac593005a15da131ccef18fe060468f425d84c6145c12e444b840a05ec7bf444787e60f9c631441f8b2616442a2809c883b16c42a3860487eb16142a283f486cb124421a84bf0b8e206c317861f1d9a11ea0b4c16909820d9220cc419083a0f4427d441d9aea0fac60e44199ac635a41ef8c1a880f05ec0b9801285bb0c1416e43c7878e29ea1fac55100310f1e8328ba6877b0a8c17a43998c2e1cc2160c00305810e5e85882c50b2e397a1c7c4df0b6905b621d85a080d305b40344251814a0942078c4c106e23aec0ec817101e10e062ba86fe83e707cc18a807f0501054e008800502a50d7e1038722859f081476b4251816a004a096c59f024e1102053c3051fcd026603882fd032d01be04c806f00d6029c09686d7053a0a644bb412d814e01bc36b809900d60a7447e8eab13ad029e0968913013201ac05389dd05362632053c3c7013201ac4ee829513590266053806f0dae01bc05382cf01ca02641af825104990d7e250876e8133128431d809909ad0b3e053806f00d618ec08f80e9013632c2159c1430361029e03582cf0566029c4ac9087140e057e8729028814f0b3c0378a0312260714854831d02be27f487580a6862709f425281311f410b3e167806b12b22ee44d642cf856601bc4d68b7f154a281a15ac313071d0ace037905513b90a861a583131e5104b682a806e8137033c068892e80df01bc04d812d118e0ad43158f8711a109260438c348407439c34a835e825b026c037806b040609241cb812d0c560b3c07282b3131e256c14d8381019e0a82167c62908560b3a096c3970492080c04d806b00de0e64072812d00d60a6c15986890d2a19cc1c0842b21aa18ec0358949084e38c2096c98f06be1a54339812c873301bc02683978406026c03782b50c5603944ff42b581360ad4037435f853a40a2096c12d12410ad6035829d049b18ec6a942498406026c037824d01ca3aac1af806b00de026c101824d01ca3aac12482b30732159415a8eb5072d0e66035836b07310e0657b895a84933aac0dd83810aca24541ad83970e2219541244399853a01c417f801f0d3610ac68686831dba150459243978c3624521c0c42b0ac218ec2c843158c123c1a15acaf711b50936101809b00de0394128809b049a01bc101806b053a0394159806b067e0e0434a8bcd12a10ace1ad835912b50936101824d00dd094631589fe849b0794486424981f202fc47a4203813601ac037824d04a2080c4b2804d049224bc57b84c30ce60ad44d7420380d60d5c14a8f87009a0344101862b12b60a8457b4251849a026c035806f085615841598249062a24bc57b863b0cf61c3c26189af0c56094484b4315856601ac14a8f8701a2080c315895b1e260a8633c8661054227ca101c29515ce2da434a820312b50ace75588f11d5601ac159831506bf18ac48a43159d562b9c34a870906662452159d0890c6a1584215857d0b290a860398f8c849b01bc04d824d134a261426189ff04af18ac0e8424d80d609344d28951090a130c4ff424d83d62432124c35906ae24ba04dc09b117201bc1d688908137026c80f806e825b43544c7409b91fa01bc1d6809a8203062468140cb81824054081409b813601bc4a189d7019601ac07289df06c2033c1588977139e109c21f40cb80de275c215809b128603a406540bb8ac202ec83740cb933601ac06689cf00e6109c0438bf28193401478881c2813701bc159804d13ad026621589d680df01ac1af8429119e0e6448989dd00de18a43158cb3140d01be04589c705f60cfc1e3898d05360c5434a87091452281c1ad903f0c32159c2b483bd0116271c17d833f101a02642aa839700de0a6c18a869b0cc21a5459981010192032c04d824d0d1a166c150907a813301bc04589c705f60a6c18a86970e061a1419f880d0c22026412b85a50b4e1a3c1cb806f062e0bec14d83150d36198434b868b16660404065809b0492192409682ba878f0ac44fe4399885227741af83990c5218ac5b08a06873326b403588cf07320ef621389f08733022c4e382fb052a0344599839780e627c212bc70304ae18421afc06b0852233c4ee895906be0e5c84389ac872f233c04589c705f60cfc4ac837586b2107a1afc9dd0116271c17d833f06b2281c3158485207e1f7c07c89ad0aca056434a869b06d619cc38486830182295c06385b71dae080414e8071046607b44c6823d21c10c3e14e900a860f033416fc29517190b360e38383007a0232115c63b2061051e1a781c71f92051c046c36d0456023437342cb86e2059c185877b040e0bbc15ec09d007d) (ReplayFast.packedGroup 6 0x21ec185861688ef14ac31086230f5a0c1c31d80e908ee18ac4d54623935214ac18386218a561884312862310b1189631588808c471884295888110ee3aac08e884c8c431eb443f461f8b6e02da295c61f0dae187c0e2c63b0942420c26b84a50856050c4ea416b851e25ca05bd0a9038a04fc15480b702d606bc02e852a8c3f415430f90a913b5187e18589d913b604fc24f8617855207060e081b0826b127c09a460f86360762303c0470032151c2c742b38bea099a09ac30b02ce0acc09a45e981be3e622e8c2fd00e207b46178c3b0bee30ca017c02f016d172e0b38f9e82af18bc0ab45c58b8a20f22e3c3bf1b6908766208461180e342c10e8d048b8b0344496437b86760be414e837a857b0f0c81e84eb057915b67a590210385074e14f8be903a5084e02385910b2a15b410945bf9dee405c03281d48b6b17143104143828642a2055c637015505163cf81448b6702c4217855500b2046a0a2c33b052241ca012c56104e20bb42b180b3085e3f842088025028a127c88d45af8ac209c417680b31fc5169e1b590a48a9f0d641bd447b92d211ea1fac54707e90f1e51c83c683372b1c0cd410d89860432223c487088d0bb620a854e802b0054176449386b2124a1c6ca3f0719157e00a855e83e70dac0f943f58afe0fd22bec57d036d15d6111822119010f1e09f8a7b038601041e3448b8616122a29ec71f00dd124e1b0835d133d0aa60b082a8814b0be405243878ce61c241c3440b83da14f213ec30b21f20dac29a80128287127c09f8f5308a616bc205413584fa04d40d840fd82860ec407e4169892610d40b4431382ce0c2c189813b21e6070a189c69f02ce0c4a292c0950b0a036c0d1907700250b4e09e834f03720a8c1b585a705a50e36181838c887b15d4317859087f3295c0ba85250b6e10f2034c5cf00d10e061c0806e87ef1e8c2c6425f837e097a041c07f05460c140ef8083008e0ef619383f681470dac10283bc812b090c06b83f9014602521d3cdcf010908c67088c4d046238a20cdc75503350e96151825d00060b421c5c1df0b6216b407a8327008e01fc1fb42c99cc20b241d383a507150d9e1b3873a8b570f6474845a79ea203d22d2c32d063e0d9a286c50d0d39064e0c181928b3f00e4804459b89c61a722cbc4a30bfd161608c811700f6068a0a0c28f1e8901f603e81408afb07a40da45718b22164c2b4c545008d158e2178562871b0a8c1a7813d212606b61c681ac821b18bc2e9810c800310bc000456787823f346ae406380c642d2000c0b12142000401b811a8ac702cc2b08fef04e1157e1b682a306063b622adcb991e6510de2e18436882b10bc0598561082a09c22acc3590d0114be87590a11c6a04c418e8c2d0a5d155621780b1022d074e1ae81d28063401c2578f990061154619382808a9f10bc87e44e789ce36cc2a08fcd2032357229ecd2b211e1d7229ac16121b914be00980d71f31142622385088a570c747d644478a56111c18b452b87c20fb41f78c668a23337c669818917f1142e640910307b631c2284cc6518fd141602283b68a07323c752821d1c0113fe0f689228227001c002811289fb248c0f6893a89f7001c51644f18a2613c42b1430182423c920d6c301035913e613689e084cf0be413344f781ae4312154c2a9026a10e227ac42f09df0db406c81d5022e05bc0d144e79c2e406c6d944dda1163d1226cc6fd05e905a60b490bc89a313dc1bf41c983923c4a260c23d0e8512fe09d81c28917127c854813f071a06c20a0c07b002504ce099814100250da6320903683b7123c82b40f1886a123c25e81db0f96037c07880211dca0c3218ac239051a42da08ec239051a15ac08e42578a8e01fa071c0e3203e2322071c8c904ae038c45b8315104218ec07288cb0c560a746a943159d66223a071c8c904ae22dc45680e310420a542618aa51195038e45684310c760e841b4889901c6414c4658495117e18ac2b588c7077e36746bf853506290da645684c306d2232a1d0c5470abe165212bc8c90742095a052c12b01490e8645b83a10c762294410829b01ca3e24465444b863e090c59143a1916e42ac07288cb0c56231c31d88bf09ba0aee15d83c2826f0d3c7e4813706e706940e342579192130c45b88a5115a095c46543698c5609b219ccadf20e90c5e7378e9b07d2320218acef505b2211a15dc76905750b2673083a70fd10aee29a8f610505084e2a38018815717241848f0b06d215c42ba856d209202ac18e8212821b18bc086426b85f60cec1bd41c99d6e0cf41ab855a82af3c2c13582c909fd04be09781c8821b0a8c1b785c9176a0c1450a856d0ae20aea05ec0d902ae035405e830d00420c7405481a5021a10e2011c36d06a206ec01142bb8156084e25181f4803b181c1b98b9f047a0d341d0906301ae084c00e8a090e55097e121825c803f0bfc00f40a586760a5c0f687db062e0aea011c23d00460c542af809d00fe2dea011c23d06da0d440dc8ed104be17a40528023067209fc070803e85830db416081d485db03743e382c181b2055c0b781a50d9a044401b81c283eb180c17782ed0a8a2e1a05fc0bf066e122a0b9c5cf06d606e41a7830503be0a8c0f880a708963d4400c817301ea2eac0fa801305a2090c16044bb8d2a12363398ec88273052409c848c8967151c193425d86d6))) (q (ReplayFast.packedGroup 6 0xabc21780bb0816259a021c8ff11ba010c47b801d11e6062e5b2834a8203010c47b88ff05fe040424282971a89040647f82ff15d2351414881dd11e5010e46e817f02020e5c15788ff05fe0d640c58cd902a2065424880431e92206c48b8f7f1ef625bc14384d0808700dc0218c191a4e08846a24195832a23720c5c8dd031606560ca8912831724440958101072e23fc17f8491031605641b28287090504060808911032a244c248839711fe0bfc2918287071e36440c28482832b0e5c47f82ff0ab2160c14888f3210e0a1a080c8ff05fe040448981950912241a080c39711fe12ec1578101071f0bfc1ac837f0d2a19cc2e78523122e40fc0ba80c10aca0564063838f01a623cc7b08ed682030bfc1ac837f0d2a19cc2e7817f0ba6339448b815102ea12440ac84810202017c33644bb8c52174c1434345867e0d144bc441fa1ae221a1d0c8f7072f0cec47f4339874201fc20f41c5853a0712109c6fb04250c6619f828d06310c061808397067212ec63945579de63bd229eccf90302336a1d3c03b074d14ae0fb8f4b0072046a156c16d055a05f228fc36b20bd144613d8f9089b30dac26c439f873e155c0228eb88a17392c72983d318b50d8e2a2854706c5142646189bf05f6274227fc995052a26da27ccb4310de0a4442e44dd85f222ca25dc39707ae32321cbc30106720fb41ea8c7486730fc41f785aa8603142c88183f307ba3a12162c44d0601044e24d8f2302260ee20d4c339072e0b140d4446f88de06b2258ccff030233821c9c511072606040c78cfc872730840c28c0486730e5c19c83e5079a31d219ccc6707b2398a116c35b0671086e10d912318a1086e10d83e907ba386a0ebcf2103ae389c1f98e2883af0f741ef8e328277075c25e822d02760e4c3bf448591d218ec474848511aa12f481888e4890b23a425888890976121446f835920e2209c19f8af70ce60c3a25dc48511be23a431584c311d512c60bf88e90c7623a444484b111ce40b447244b18962209c24288df1b8619e432888e1019e2eba258c8e90862135c474849b11c9121680f88e886bb0d7406684dd172111de1cd8c05031a334a22dc42b0b2906b654e8a1103022ad209ec2a3212604f451f834f0359115628785150b290fd619383f4850f2f2447f40b3816615841434101985204046c844478fca2932210c6350ba50df603f83270509024e25e86e70126078a1b1c6090c1600621a5c33f05220bfc2a7431786363f4218ac0ef02810c4e47f8307828a41c4107891085af3dac28f4145a0e223dc4898917121e18ac20a82ed028a23a448382d711e50bce29a852485af0aec14b81ed0b8d0b4e14b8d4a80cb019475342bd97e21a520e0c06300de42f40e090ba8543102480242658a12111c132831707ca39ea132c3f12225080e4bc81ed136d050e5948142838b25e414c886e828721bc428828d10b90506031853c81932b2c00c40b7933a13e44a24063816e0b4c03140b7816e018c84d8141016e18ec84184a50942135c215814301921eb422d830b056a278c4fd862b096236420a0c1c5016d04fe2e1854a816f018c05b88670626421c132893b1392080c4db40b780c60a8405b8063062605043158277210e43fc09f895c84ef421c44341418616018c18980b70686116c84390ff02820ac413b82bd12ba20c427f82f906fa255434a849f01721c246e0907508ba16dc6df90f91ded0af614e82f90e3509de031814105620c4c05b908721fe0d0c443885105f20a5c1be887f0d2a127c384861f20e9050603180b710f60c4c84390ff12a604fe25d837a816f05044bc806310de27640f68313128a0c2c22d80cf13b604fc24f80b913a201d41df90eb016e06dc1798276856b0f0c29882bc84ef30c45888cc28283018c15889d880c70504031834b06c64262031c1411d8e018c13b885313261eb44cb8203208a249213bd0550282411416b82b504ee05047638063060e18ac24290b912310c1e76384a10ede26ca16bc2b504ee3b1c0318eab1dda24dc24289b4856b09dc763806310be20d431580d3062a211476380631d56218a13bc1410f5a3b1c03189b9208a05043d680631d8e21a4183893c8283018c0a08995011621720a0c4ed00c60ad45bf82770b6e3b1c4db835702810ad603182b5158e022c43f42b590ce24ec4db80cd172219e4328848513922ed42b28421137d050643389c901a215ac30e870d0d0e0504878897084a33e740ec81c186362c82031c1c1208a018c0e089a705ae26a2031c617056a070485f80c700c6094416b84550c56281222aca05062a262a13bc30b217e059c1b6852a84a3070415a861700c60c2c85f816706da11dc14a8b210ab60c748548a1905de08042db82771409018e85f90e90616059c755838504a2018c02c85cb036a17342ee85e10866115230bcb7f038111de15a81c116fe221c31590bf018e0c544288eed10fd0ad60e082b510de2dfc4f0836d02ce42fc18580c708ee25e414782390c8a16dc295c5cb05de018c18e8f35038d11de75589d8838311dc0e0863b2106129425084d70856050c4a741c18a56127c09f847712a60c2c15481c1215114ae4aa847788ee127c310861708ee14ac42e820f13620ddc5a1815e8c2f11dc24f852b0c2e188631d908309ae129421581428c2f0d0c30b82f906e9185e24f813f2152) (q (ReplayFast.packedGroup 6 0xbc4178eab10f500be4178851005621bc433814110460bec19d802f00d61764420836d0ada07b400d80870b7e0efc03b8c30805f21fc015886f0146221c1ad807910ce20bc0a0882305f60cec21a802f02b20dfc34a887b0ce605d4420817702e217a4009802107621244229402f905e00ac43780a3110e0d6c433814110460bec19d837f0d2a21ec38490750b6e437c015886f0146221c433882f0282208c17d833b06b60dfc34a870920ea16dc81f85650ce601e442080c1018e0b3c7cc830d004200ba051c079005621bc433882f0282208c05188410b060e02051ca2900f3214442e8079005621bc433882f0282208c17d847d0d2a1c24199841e80f300ac437835710ce20bc0a0882305f60cec4c48840805713b4417401f869e04ba00dc11f09da006c4e8801f139a18ec2158ddc803f006c4e583ad003613b44e8401b80f2130c00d802b01cd006e00d813d02be2124315835b003e18643888655052e1a2200dc01f0c5641040b4801f0c56057c1ad891d1d5a006a00fc169014601e409e811f0282007c315815f123a066c0f08b390536225c038863b18a9078603c813d0282225c315808700e218ec5fb419b86b605a400f862b0146057c48e801b0d2a1c2430d8079128e10ac14d813d023e050444b841b010e01c4627401f814618ac1ce80a3027a047c0a0862b02be228c86a86730d2a007a051c1690b6e18ac0af813d109220e408e8857023e04f441c887103c22184763881f0d963b1c563819b0eaa120420380a283c304f4315833f00f2050440f804b10e505a603c84bd045601e402689e2805700ac03c415f8c56047c7558079023e0d440f08169045e0a74166815f126908be03c811f069604f404380e302d20bfc03882218c760c1462f42178ac2116a0f0c21703c1087634a837a83c318ac19d81e1023e08740b48221045e1e94494422f8676078408f821d04420ac44a3422186b603e434a867321aa05a210ec16901c6225c15887d11155078603c81eb023d07160f080e282d304f41ad8079067e18ac0b48217103e03e408f88730d2a1c24025883903ca0712025c35b01f21a5438482fb0b06295c0258482842f04f40a0811e838b0ccc42b4169827a21840b48ec7023d05a609e88610c56091c40f816905ba20e423b826d10ad05a609e8861069a01e40b48839059a047a0b4c613094e047a09ec13d215601e209ec07920a601e409e8169038a038c0268896838b01e421882ff00f218ec19f862b207e35842b2840a82d301e424d863b044204f407185630c56228c14b8d52827b41c403cc16913ea18ac09e8217023e0504461816913ea0d6c07c86950e1201e419989a280f305a44fa813d042e0ddc43a808b023e0504461835b01f21a54384822f13da108c03786190d361a0c2848023010e26040e2807103da08dc4f382330a8202e41008c3500f217442fb845d043a405c618422f827a085c43a811f0282230c0b489f506b603e434a867321aa252a0b4c13d023e050410b833b0c5e0fe209ec169045e0c4409e811e845f26fc0b482f906160f1c1178306878f05a46a28291052e268c2608980845f05a44f683c7023d05a619f816913ea08bc31483f991860ddc2e98b61210e04344f8894b134614241488558845f05a44fa88c3045e252c1fc89f10b0604344df43f982d2148c4fa422f82d2435c4fa416982d2230c4a5822111860bfc4a5862b04da268c19f835b06fe1a54339870913da12441fc4169823e02f44f6414582d208bc0a24477909211dc430404b82b216dc025806e88ef030c76581b9023d088631582ff067e17644f8811f05fe088423b806e84433acc24082af0ada18ac2c1822103da18ec69a44a781ce120617f862b067e176403789bd01ee279223bc361144a19cc34a84218c56442a073c11f13de039c56389c081cf27d44f7849b0842039c4a64421884223144f9847713a6160c31489f513de126c26b842b13d111de08f83ad13e910864f989f520e2018c08f439b878613ac2748ef7001e004439943938726038a0c9c39b032611da205c5f90b250e5e25384d2871f0bfc17e89b686cb00341e4430f8a8a17342b982070a7d0c261c7836506b2421c187848d0d2a0c2407c430f871e0d64187438f81163b24339869506ca421c4e4862b003d0d960e5837701de022c07480cf06ca13fc658436586b20c3c1bb8b42861f2f74135430985360ddc846862b050e3aac500411f823e23e4483863f0612047c04488f8823f0c3c484811f0842241a187c30f11ae18ac19f8907208a223417f822d0b6e241c18788d7023e05e40258902861f0e3c414829d071e40a434a867306c9047e1c78829067e0e5c484835b0c56047c20588d70fa223bc1b5823d21c20c3a205c901120e12f40f08902823f0e5c484838f1052121414d862b06b61a2434a8673120e18ec205888d023e0d9446b440b920e0e3c4148397121224142428901053618ac1ad86890d2a19cc25a804d11ad0e3e1cb8909081624141c7888d0c560cfc48189070862126c79788d705fe1762205c02b120d0e5e2618906871f41c448343659d9220a21a5ceb3028108864828eb312fd07761db8519076906564d389a9032a22bc4798a39028106564988b6d06860bec2c188f3135a434c2e789a90d2a12443398ec910ba073c0ac881b1ebe26c44d380b1070e) (ReplayFast.packedGroup 6 0x1a544878673085e24440a282a911ba2b6c0638584817310a447f802b050e06ac2148287122e10a447f802b0536430448990290d3219bc05c889305f60db401580fd02b20f1c039819681fb10a447f81d5018e01cc1318b32817310a447f802b05362444860891317da16dc48781670616172c24f80b90b4603f430085ff0df216247d283ed043102e60b3836d085223fc015829b2182244c5f685b706160bbc14f90290d2e1c0c488849f0b96243c34a835b055e0cf412386110d1a092c37c80b910a906ae1ce88dc831f02e4692416d8bc617bc2a3816d00fd05e60f6828b09cd05d67118e2b069a31520b8cd711aca0cec6c1415599160d34747411389aa3e9c26b906f081e01141f0402984c600a2059c6130107020c0558f8701c502ae08980830166229c8438523015622ec45782d7113902ce0418113210e0dbc0718155016609c431782cd085e084c7e94155915e03a4279889d005603342a188ba8227435c04140e582ee38aa041c0e511a6020c44f84bd072a038a072c63b11a5020e469863b010622a446980e3112a0ac42b0842b03de085c296824115a9020e44a80e50c52234c071842b0106072c0aa88250162135c7d3811282ab038c469842901ca18a42158083116222f419e824706ea0a3c17b82f90aca22d42c98571069e095a072c083116210a40d588bc8107038c4698429117a03944128895048e0d6457b86730d2a290c1bd82f7116a0e2c1a782a30b36020a072c429117a234c14b824d11a6038c2168629210223441f380e481e3025485085b3004103960bb8d488193027406440e192ba2c7c81f40998532026414e88a1062a121204cc29d053225d401180ef1062419c072829d053225ec41b818f085603bc86a86770cde015c037815b093605c44b583c70131008e0aa829d01c2419c01188fe81c30a740aa80e103ca23ec25e803f038a0554070823d097a05d4078817903b503c6077807100de0f1c077803f010e126c61040e185320a740aa836d007e03bc4ba88a100e2121407885bf00de021c0704155853a2d0c077883703d6055212bc2a70b5a14320d7c57104ae06ba200c5a1003106be0d7859308aa01fa1ffc3d318350fe60bb806e87df30741888c1a80c7018c03743a998da0c0463d42939cee3a341a68c88811f023c1f741b59b060f546b241b198f20c046434155852623b209ac315053a23fa072c0ef01ca20da01fd04520aa00fc18a829511fd00fe01f831511e500fe822830b01de00bc18a803f02ce04d40da8155036103860bb8c1c807f42fc06f80e102ce0ea41b890550616419c2df877b04360c3c2f085dd013a163401f86671e810fce60283f188c63072099c1330ce10fbe1ff83fa85930fbc1e682c918950fbe627801b1c390fb61f68c4f076238921f6c355079a31321f5c4b90ddd0b9624c82e487d300141dc43e79f361da408c43e5802a269a089c42d081e104428a811287c717b428643e1893641aa110c07504c614020ccc06320a201ba095c2c9191d02ee4a789550c760f8c4a08347107a255446c831511360a741f0895720521a54384862b06b601c421580570c3604ac52780bb0ad6247c4968171127243f40f68c3b167234a2095c3e312820cfc3158347107a255446c831511360d6c17f80710856121c0cc808702560884581893921fa174448f434792aa18ec4a7895508622364058834721410f8e80f895487c3130c4aa41018202224a1efc9310ab226b21eed0cd14090f6e18b8ee887af05dc1e38cd0843b08746ba8d8b062235a210ec21d07260f4c6b1421d9ae60cec6b3421191ba0f5c1ac86730439082e1088b2f058a0b246fa8e21041637221eccde91bce0c446f243d79d92237200dc3e900350f561f5801a87a70f9c00d407580ea006a1e8c3e500350f3e1f1801a879b0fbc00d43c78912006a1dfc3df00350ec61ee801a87270f6c00d438187b2006a1aec3d700350d561ea801a869b0f4c00d433b87a2006a188c3cf00350c061e6801a85bb0fcc00d42cf87e2006a162c3ed0035066e779819a82830a8c0a041a183420d92147c28f06b9024e0a48092847f08f4225413b8a4608fa098c13102750b0685f82c0833f067c16242cd8c5e16d2096c47502590b2e1b084d084370b2c2e541d78036086c78681d685930f8400d42779166099c453417b82f6036c10284d8832b06544ca414f852e0a444b3401789f6005c0a742659ebe10d4232407380e6006a131c427003508de2398479080106be051900f0b25064614d8962831f0a6414e8972831306dc0c880e2830b06bc1c9416984c606240c2818f181903b60b4801a802f005c00880ec846715f408d418999de33540c48bfe845f099400d41e180063bf480183fd0ddd01a6034871883531454791419b8df21b4c13f4177877e006a0bac3711de6155c15d82d906a9020e0ef863b008e020c2a3845a82e30e2c182863b213a107409f808282d3142c8578c5707b239220afca61223d0506182911e827b16c42d6837c80ef01dc00d412f871e137445d411f91fe40fc48b40e78602006a06ec4550771030620c801a802b40bc06e801509ea243a051c1a9003501e6164801a805f022c015c02b105e2b1c43f402b805620bc437814100f22104017886710460bec19d862b110e148c13b806b09f2156203cc02f005621bc315841e805f)))) (q (q (ReplayFast.packedGroup 6 0x9fc142856f011e005421a81110152027c203802108a1023e08790a9038605240424015802a10c484384c5037209c40888323011e3dd40d2406d8372421c00a842f08620c7c19a8243048a0fec7dd810f021602a41c18271027208142c0806d038a13142228f4300f101b60bd84070b7a01b205ec627000a432418280bc81a701dc6098c230446305a05ec2a30642161c2998363062e2e1c3bd8398816b3acc057c431003902ae21880008127272431589b68003000400e405b862a007202cc3c31f2e40ec1fb403380660de40cb403382ea016c265834d182d008e011801d071a0432011c01d0a42276c019802321ae0164491852321ae25640bb862f0616421c15a8931051a016a02cc523003a00cc31780230a420d141b7830b0b92421c5da82b50aca01640a7817700b7384426d8e2a80b30d644c689ad04720a34069827303a60c62019c023003a148486b86130156421c4ed8347131627144d482fb0391008e759801c800300cc02c800101ee00ba000c0590066016c0118eab026e000405e408d80a60bd2011c03304b60164015802300b6021c03a8c1680b7059418a802a80b30134019c03300b20d2c25e81c10262070c1c180a9013e03ec307405980660d2c01983150056005409b8ec7130e270c4d382f9061605e2019c05900b600bc75980d903d6038c04682c101aa00cc00f408d80ee305a02dc14700b3096c0718059004603bc02d808d06a2092c76d408d81c6096c02c802301de016c7a78eda80b3016c02c80af03c607e202cc0df00b6038c01584bd00b2023405a8041007a024c10c863b09a60f142fc80c08433351460b818d19ad0236015808d00b5037e09080de83d700540f540df80b6037c057801503c607ae0a7813683c702a404640df805607ac015805900b6096c7a58275106e024c60987cb06e208fc7df8c1b0aae030460e8301183e160414082e1043e306202dc25b03c608641c284bd00b2024c2b6877f00c2094402d883701be0c340908beb1826093c426412180ee038a02dc219070a078c0498059182e070c0e3831b0242016c6a3801b069a35341e28d4884a308640f1805901c6096c0118eda8433096c0f1802b004610cc1318d4a83c7078c75981f9826e435c05e41e3897a071c0e1877f063603540f1803720d905160a28218812712f4128405b9e021124049405980b2016c144904d0385016625e8f9d03b2016418d8ae2817b00540a7825b017a43041438d2505da07e47e684df0786128c0eb4287829e095c143828b83da262a143c8b3132a0e3c0ed42719e620dca12bc99103da272209bc25b002a093406c8136849b25e44ce828b040615b4692424b95c600cc85a419187620e4c1888c171a9e3eac6a3416b832205aa0f2c1e5190908b61168e1c82ab055473c424787de006c1d88d628483383c70883111c29086610c8e7083cb0794739423d8b7a40f2116cc4f069a389210dc62907950866743834d1905085e60d83811ac505160a28301070231a20a2ce6507a231da032c59300ca028a007c5051e86137c0a2800f1de9084e60d83cf18450846600835d17f907be1e88d6883cb0d341e88e8883b70cfc31582ea83ab323c1c08e9283a30bf44da41cd869a346a089c42d214202c408941c5a07a3e5c80b8ed6836b06d4180838118dd06d663e83d11cd5058e0b18e8b190e0d3473a41b19d420f4464941ab879e0f54641419b833606ac1c983bf191d06ae63b82dd1d25066e6498ea507623a5a0cbcc291ade0d346bf417182e2323c63483d3192505c60b88e7d05ba3a020b8c3d500363a920b3c16718ee323c1888c6882cf059c73e83b11cc9059e00d834d1d2505361e883cd1cf9048e0a683530245058e0b18e67070231aa0b1c3d10361051627083af07f504ce0da8c1e823f308c1ff8c20820335bc6c483011afd03f6117902b041503e61648e1f1c5a0f4462840e58b9e0ada05cc171017235a41808d7481730f3c1ae8d628087053c4ce828b12f1009614b8484803b010c04580b9090a009400e8156804b022c05c848501ca009448740e58852039407e82f70201010e47b80e5011602e4242842911fe03e444982fb008603f607288dd0172121421488ff122e0a1c1368421057a23ca07cc42911fe022c38f830681cb10a407290d7050d0396045801511e6435c48b83330e1a19442b589110846244c487842f09de05dc0e6408b885223fc015808b11ee08440728917085223fc01587a511e60dac05c8485047a0a1c04583a111ee008c81490c105f21a6c0cd822d023e19842db85651dba3ba410280c701be086c44980711a92105c08240e5a1ae2374015908711e6033421482df11fd02e605c88f7005e02e447b8145060610a407e8287054623fc07c836b185a0a5c0b3890f012a14940b18161069214d448981330df217740724167885e243a07cc0b911ee05142af88dd085203f4143891701f223fa0a2c42911fe03f448b8287028a00540e888f2828b10a405c88f7060a040207ec0fd210e23ca05cc14511e602e407ec42911fe0b5c07e4145a10e02e207ed0d711b903e608e88f2817310a405c828711fe245c1ad80fd112603e434a8709028a005419988f2828b02e448b842911fe03f4449890f085e0a1c1ad80f90d2a23741c382d281fb10a447f82f9085223fc15780b9050e245c1ad833d06fe) (q (ReplayFast.packedGroup 6 0x24c03a804713b20276315801e8127421c214802d0c520274848808d040e024c847826713b6029621b804713b10276014802b002a0ce40fe8437122100b60468029005610a484382e3060a0b8401685f9013a02a4049908f212201b40f68f611ef621544ee409d805a15e42f785f50bf2150404682e106160bdc1038201005200ac2148015014a02c421b809d1ec2011c22c80e31f5605a427283cd06aa31f2058c34513b602ac1bf869b0d06262c4668077052e08d2052c029015200aa016c30505ee00a401584290aa6005401686290bee02c4059822f01aa0424054834513b602ac1bf86970d0a1a2c4c58911038602944e240d5860a00a40158015005a17dc059822f21a215ec185842906d63ba484380290056005400482031a5634c420d8cae816702c4014802b002a0eec08b808d005200ac1b5802d0bee0c2c00a827901660e9c07340b3811a081c014802b01620eec00a815d023502c6014802b06d600b42bd84f70bd617dc04682e105b608141038015013a116421c801300763bd4073409d805200ac09c801c805b0c14185808d040e421c014802b085200542c9802d0cce02c437c80b3086e027400c82c708aa028c6948009040502ce0468029005600542c98667061610a4843800913b502c60468029005600542c9827b0cce00b4170830505c6081c2a9826f016217ec7bd851302520d040f9801d06a2155427840b1811a199c1028207005200ac00a85f1092209642ae80472202028c7c981b2811b00a401580b1016615ec2a6857901aa02340bd855d01b2124405880b30ae60234014802b0af215ec2a680d502f6157406c85f104b2011c00a9101017103661828029005600547bd80e721a23f7401d820a811b00a401580b1016615ec2a6857901aa15cc185836b002a000415d808d094610dc00c8455017102362fd80e70a26068400c82ab01190356014802b002a179402984550a2e082a059c0b1005200ac00a80b30bc6177c2c940b381aa00a4015828301b60dac140832d01620c2c00a82f501b202cc2c985f70bd60964193851501f902ce1b585ef04b202ca06cc02900560a0c06d8281065a0004369817d024e03642f785a101650366014802b002a00042c985f70342039a06ac02900560a0c06d836b05020cd41968edd0162173418787a306be1da4014802b002a15142c985f70616154c137823701f902c605885cd0ae6169a058c36b016e02c4059c5470af21542058c36b016e02cc05840b78b86438a059c07f0a2e0f02058c02900560dac00a859305023b742d3832d063e17548308566814f000405d409f803e115c0044059800202dc004c009003f00a4015809f002a18a4469801f136200044ae833f01660bfc0588991052e15642a78a070d2a173c3398adb039e031c0ac80a700da167c02c40b191a600a4015801f136202a60fe801c813f234c00f89b10002257419f80b3005200ac17f837f0d2a19cc56d80c7013e0b0c00e409f91a600044ae833f05fe1764503801f136226445008297003a05cc12b818f1409007e000818b12b9002619f80010012007c44e89310ad6027a00fc0090c56007400f8ac704da26a200fc62b000209b40ca4009803a007c004836b0c5602cc19f837f0d2a438419f862b005200ac165831f0e0a081405480b10a3619b408a40a9867e18ac014802b048a0dac81f856509ee1c14102820701c617644fe800b13f10026014802b05860dac31581b905ee04bc1a782a303be02a412e825f027a002483085a50a1a004c2c787bd0fb1007e00e833f0002227400f8565013f0bfc070401f805200ac161800112460dac14184f7040a0bfc14b809f016204543b6801f09fa3492066d011054a3cda05ac5470a8a15a403f83bd0c0d01d618285c30b5a07c421b859680e3090410683d880b70a440ed4059a0b643242ca402f8602302a014c42900b6016402d807113c20d84067802f026a01d4014402f80b600bc4ec805b00e227841b0801d019e3aac4bc8263087d01c602d9087168608844ce405b80b600bc14e807101de3fc2055c0b306b20d5c84380aa8167000487f402f805e000444e402f816600bc31488d30c56408c45d402f8852234c45d833f01de00bc1b0848d0d2a02be097837e8153182c19a833706460c1407a83a4812306d40aa404b9056012c4318ac710ed012e015804b01c618ec0cc882a809700ac02584c310f9012e025862b0151012e1a18091107600ac057886b009621da057c02b075a20aa054c42910d5024601584bd045621da045d08709860054048808b015e02a40a140af89da022a048c01d01220ddc00a802b062a02d406680ae816b00540e58b8c812300540158425011614844ce8315012222ea057c8af06122672054ceab0865022e00a808a812301cc2804015885210c4217801513b101660008944802b10c42178059002a421c4d3401580b202a43158431002a26c202cc269015218a4218842f016a02442918059015e26340bb814f1a9102be05a80a90c5210bc21880910a4601641468d4902ee27f2055c001126102a6218842f016a261c2188429085e276400a8431085e269c14680ab086210bc5b48952813f0a5c500895303b60f92047c29713b10056218842f002a27e2036d091052e34940f68092804310dc2594015815e005408584af03850056036836b0a3e) (ReplayFast.packedGroup 6 0x2044c13b000102167d38000809b0134000407f8986000203ec643000101ee3eb800080eb40b40004071a0620002036cf57000101a625c800080cb1324000405d898e000202dc48f0001016624e800080ab125c0004053892a0002023c4bd0001010e2158000807b135c000403989aa0002018c4d3000100b62668000805712840004029800212e426785db04c900962988f6105b20a0a011c49b000100868298000803b000400e849b0856242a001c003066217e42f682d0803b00040e3801d158e0a841b184311d8e021c5768a1307aa2bf200fc01f00010076000849b00020e0c26680150332054c24a8ef70002071c1508383007a133400a81991e76054c7c0801d0181007e21580e2803b0cac19885e10bf20bba00cc001018618a4254400b8c760002004c247184235cc1a68d668003007400080291d6600aa000c00b003e00a40158015001210a400c80430042008c012830512de015401691210a6e164c314805d0e32000404284fb00b100b6118835d0702314a012c0150a8a29fc890811880470c141518f7f0782039418d8fc307c6057c2e080f880431c6418280211efe008c6ae80390791007e0058429001200641828043005200ac00a801f0042008c0668d5c8047298418282a3202603e41f185e106360ada010ca6112de00840518fd9000a189a010c2092021007e005842900120c14021802900560054692801f044e0894011896f0042314c02a8e29224214dc20b8e3e804300240118029005600540108a7f0231008e21480090086349400f820d044a002c18283c1187a00862148009008634940058305054600042a286d12242008401185ed0bae07d4012831b02810096005842900120c14021807080470b54349825480430c142ed85e70711007e005842900120c140218d448033002c0048156801710a40048043005200ac00a80010032184c3178523004204bc041801f067e0f7c00581ff03ee3f342cf901b00c9002e19f80011a4a13f42ac800a80430064014802b041e008a00cc4290012010c014802b002a000400c87190626122c126852b00da34940ca84fd04ae0a2c08e8970803310a40978019003f10a40048029005600544ce8979136e08ec0bc81ff211e3f3480d8c9d045d0066214812f0012000400f809d00b60652005c98d0476271a004c429005200ac00480010032159401085af068a002c041889d11760d6c31590970e22007432a80f7015d002e010802900560054016836b0616002c01285950bba0bca012c30b06d6005405a85ed027e1dec0f3906880170084014802b002a0c2c29785af003215bc1b5800b06c6151c2bf80b500a617fc15585ad0ef643e4288835303ce43ea005c00b005200ac00a802d0032008415d830b0a5e02542d7836b0b2a039c314807b00fa030c0b0834904f6048c08340218012038c1858074803300a40158015005a0dac2c8858f09ee176c2f985f50a8e151400c853500fa0084119837c804300a4015802d002a163c02385910bb617d42d3820506d6006429a802109ee01f413e800b207617cc21b81d713b200940d284be804b00a40158019060e02fc0124021802a02d40d19069027d0066014802b002a00b42c785910bb617d42d38205008e0dac004800101c602a405a400b805200ac00a802d0b9e05ec010802900560054004856f0ae6002c2a3871f0032038c45d82ab03e2105487e816d04ed002e2b2802900560054016800900021654314800b0e3e020c44e88bb025e0d6c84b833f15bd002e2e78009000201a41828fe701061d7c44e4009805200ac00a802d087a05fc046800b057e0dac0b980e50062199c00488fe80630234014802b002a00b42e7817b0043163c3348020801700c42a380290056023404485cf02f619a4005802100fe10dc4ed40218a8a151c014802b002a00b42e78591008e17cc12c8f7907e9002e01880290056023400a802d087a02242e7817b0cd215141c7817f000202ac19f809d00120dfc06380d70d2a19cc56d88dd014e038424880210016159421d403181120e3c014802b002a00b421e808d02fe00042ca858f0c5215942b78573003a07f41a28031013e0382018c0290056173c0bd89db13b204a40184089811a00b4014802b002a18f42ca8591011240d418e816c811b00a4015802d011a05fc00a843d0852023c18282a30126002406b80db003a0d3c1b34093811e00742148ac713b5023e014802b085205fc1c780a1003a07f4049808e814300a40158015005a10f421480010156007c19f809d06fe028434a81fd17e22372050c02900560054016843d013a02ac1a2837f0d2a19cc00f80930002002481f80c70aca2b6c2c8858f12460acc49d4093802a07fc0fb8fcd2036001477b80a2811f00a4015842903fa276c1018979005200ac69280f1011d023601680470ade15cc094856502fe00a40158015087a000421489db07ba027c05d4047805200ac00a85910bce163a016c02d008e01d6014802b003a122c29789f8808f00b404682070852421c00080750126007c19f80a1086e011c071895305fe0b2a050c429210e024c19f801f015601d4016808d040a081c1b585530002029430885a313f2028402380a985560ab43bd40a580021c04383865506fe409c17f889c812710a44ed8429011a081c0524075811a081c21490870c52))) (q (q (ReplayFast.packedGroup 6 0x404885ed02c600ac011910f096e1834202800e8067001c029802d207603b401781870bc203541f8806e805b014c003802d01461be46ae402d800e014c7cd80b8803300b40298019207a1be4178402d878a00660168019000e00cc059403781da02441bc805a8067014c019802313ed00ce01580e302b600640198023017500ce0238a0e805b001c0168033018100b600a805300de00b401580070bda161c043800f032e05dc0524019800e014c00c8015005a01bc01980c10bda161c0534033802a0086015808680370054043401980560064043801900a6006c3498047006d006e00c80230036070c485401b806a3d6a00cc02b01c6001c00c811b023207a402b801a8033006400380a30bc203542f681630b3217cc0768579006602ac0464019800e028c2f980910bda058c306800e800f0124029802b0046006400880070042010c07181a70325008600e805d001a0ee41da84e307fa0142003c019003a0174016804900a6008c1b681d90042001c1fe80608033010402380190be600e200cc04706da00640ec40418016008c02780dd008201140e1404f8046002c042804f0bda17848868f0d008200e420884a50a9615a2027c00b00fe00ac79c8059011e00ec022806d009e020c315888a811f002c01180dc80ff014c015800d0046443400c40498376008c029802b0092003488683b500860062024c07f00561b3c2558329065e008c2a482ef0bc2177429d808f009200e40d6801e811f001410283b920d60ed427085770086162a017c02f1a320734606402f805e0e041e88d16811b035404881e50a4e185431685bb0e2501ae06785c480d3026c035404f809e01a43f88181031a0e046894069809e01a43f88183181e0d74605401980a60062027c0d7009e33b41c08cf08033023436e80190046019617090030c610066011802b011a00648018065008203ac1dc84e309be1384235800b02960ba41244065804600ac04680650386242c0058085009a1044006809e8037006c60f4065a006067c129834f0281018625b859d025a17f2027c0d7019a0b3c6754019811a1b74011811b00820ee4271846b200a046400c8061009e100c032804101b902361e280b8805f00bc604407d82660b3c0f740779836017460f8057079e40ec611407198460d7460e406d80e2031c0368381192901c67518e8f077e322a036c35d018d01a662d8c5906ba317202dc015005300a41164057842e0c041e88c1c80ab3a9c2c9402980520c041e88c4c8053312c1c08e1a803733740c68d58801f00a4007801b028a015c786910d008241bc02a805b0071015602a801b001e01a474383b11d3901a602a800f079a075202dc5f30051015e00d805500ae0e041d880231d39015e02a800f00363a1c1e6802303a90156007801b005231dc641835503aa01542f98c9a80ab003c63b801b19060d540ea8029028a01540208023221901563148055003641bc01c4055801e006c0a2802918ee320c1aa81d500463c32014c01b001e00a463b8c8306ba324a014c029059e0e0474b40299d420efc743401b801e006c01480568023007402e9001008a113420483fd0ece02fc2718011024a015422040579aee0efc6c94029801e00a40b3802b0036010c0904029805200862878023004100a66c6801b0762003c6bb402180860eca00dc015001e31dc00d81670336323c01085f50bde178c64d8c991b2e00a42cc852908ba400c8868c37008a141c60182b90b521ba42c086f30b72325a014cd9700fa117403740218036003c0b3819b008614740c4401b802a003c63b805307f1001e02e83b50766001c27184e10e4e0fec05f4011808a0494366910e801f2bfc00783a3002205c400d805d005a008451b804300a601c41cd402187aa364a00dc011001e06ac0d84011801e40ec00880530042320c00d8e9c802316240084021874605340954011a07601a401880532075003e00880211ec2003c70382151c79003e02b800f002200a457f903b0cd20014886809d07fa01b202bc00f00223a0402b903a801f00440148aff1ad60eac034800f011e001c0028ef5081a137c1d98f09011900a65ed8b9d0a1e0672010c01118d2324c28785310042195c1db40218a1e28dc57f903b0cd200141dc805b013a0ff40144011802231a402c8c8f058a320c51b8aff0042365c23880770a7240f40078ef5000a023a03bc3fd0479008602c8c8f058a320c010854115fe3d8403b806903c203fa03bc06f202e1184608405980a6030a008cd6b00ee0042007c00f1e21004616e85410022016437c850280b30b7416780111d3a2bfc03481e104523752008c2cf15fe016400880c300b6400c1148d2a8187008c77b83c309be0fa202cc0e300b20b92008c05d07fa030c05f84691dee0f0c0088b4681af08445ff40d585260ea41e883811cd103361df835d17fd031e74c82cf18f9030e02e8443017d02be08f80af07aa0b746b340a782ee029a05fc21b096e00c400ec323003902ce67d80b319f102d62f68547080102ce1808cf6810311bc07140378d2600dc1b6816f010102be057811e816300340c240af9b16006c6b440ab84c6012a054c44f036d029e6bb8d7f014b18346bd40a1801600f2000c1130001027e1f08000813b0fac000409586d2000202bc0570001024e1cb8000811f0774000408d873e) (ReplayFast.packedGroup 5 0x4e00c800d011610a424980030086038c0398425019e2bdc7b380cb0ce6025c34a8013052a0a6c1c281c7069e0e444af4013811610a424980030086038c0398425019e032c04b8f67070a05ac4cc400d8086005402580150006010c071800d002601cc0008c2108be32940798d4c80270f1c034806b001601d2008c3c717e9003600c800d001f000c00d400d8006010c0718073002a03a45f740038002000c0068043001e3eac28e80c4801f4154009800f000600342c085870e3e005403180430022111c00b800300330054021804a802f00fc04c866307b5003e001800d0b12024c2c08587002a003c1859055002620dc2368261062e151405e80b70191004e38f8003001a40ec0218d4903223532008c71f001a40ec004400f8e3e000c006903b002a018c02184470011003638f800b001a0c2c3018605207a02a403c400d8616002c00180430c0a003401d9064801b1c7c7cd821c800f03444954005800200f2001c0a10003014c0068003000217e42fb8005000e017c02a4005800217e4002800d800600042fb85f900460034007805900e20e041678d74801f000c00085f9004617dc00690031a5615d462782291c5d00360d48594800f04cc03e8212800b02e4001c0530056008c02e801d00063e6c0218ef7000a0e6c0df81b9037a020420980128007005400085f90056000c01080c10d9e0042001c0150056021c00180010bca009c00a85f900a600ac03783f3003e14f41df84b08007005401180010bf2008403280c080030064021802d0be617842f68f3900a600ac81d8003010600040378007103a05dc1318e8f1d163a3430a8e890af2183474340018002001e0158003010618ac01680070be6014c81d810080030064011802d0be6000479c88fa8007014c016903b0be617b400c80071e7200ac0118003001e000403d800d1e2a0d9407680370a8e158c0fd82d503a1003e001801700ce00ac02982e7000e00b481d85f3004202442f681630bc20064306800f0ad201341564017800e014c016903b0be6000c2f085ed0032008c00b80b708d615142b48ea90295005e003802d004217842f680191e72008c192836b002e11ac01685e10032001c2a285691d5202d200bc54b157e158441b8028800700b42f98019000e000c042840e800700b400185e1005600d47f582f08007014c016903b0be617b400c80070056008c01780ed02c602440c38033000201040a8860d00ee005c001826f0071000e1918002802f00b400385f30bda0064000802b0046054403d85e1081e04542568017169e06ba020c0ed005e061c0c187f117fa0c045fd4039803202b4003802d0be6)) (q (ReplayFast.packedGroup 3 0x40018047001600c2001c0010006003c003800d0b020094004400d800202ba001c00300863bf400780e301a6010c00185891e1a14747d4802300ea02c2003c0150026003441980070006010c071801900e600540748001012a01bc0438010801b10a40098043127e0034003c0430026001c00c400d8032000c02180e3002601cc0068015084a0414330869b0006038c0748017003611fc135893d158e255a00dc0010a4602241eb806e802f198434d90288027000c02180e3003201cc21284290116124c009801708f63d9a00bc00d06a20064045801308ce10a424980030086038c039842515ee19e43308abb0205) (ReplayFast.packedGroup 0 0xb000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24205 : (runProg 6 (evenMask 217) (s24205,get4 s24205 0) p24205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s24205 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4620 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R (R Z5810 u38 38) u48 48),Z936,Z936⟩,⟨Z1956,Z6758,Z1956,Z1956⟩,⟨(R u124 Z3102 124),Z7613,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4888 u42 42),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1196 u88 88),(R Z6124 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2239,Z6857,Z2239,Z2239⟩,⟨Z3506,Z7754,Z3506,Z3506⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5148 u14 14) u38 38) u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1440 91),(R (R Z6332 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u49 Z2527 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3873⟩,⟨⟨Z567,(R (R Z5468 u48 48) u100 100),Z567,Z567⟩,⟨(R Z1630 u16 16),Z6504,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u120 Z2872 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4742 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1001 20),Z5986,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6786 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3259,(R Z7646 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z276,Z4955,Z276,Z276⟩,⟨(R u29 Z1260 29),(R Z6188 u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u124 Z2287 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3620,Z7803,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z434 65),Z5216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),Z6374,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2577 49),Z7382,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3994⟩,⟨⟨Z599,(R (R Z5542 u38 38) u100 100),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6556,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2942,(R (R Z7487 u16 16) u80 80),Z2942,Z2942⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4779 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z6024,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2133,Z6811,Z2133,Z2133⟩,⟨(R u120 Z3310 120),(R Z7677 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z297,(R (R Z5014 u42 42) u100 100),Z297,Z297⟩,⟨Z1341,(R Z6248 u88 88),Z1341,Z1341⟩,⟨(R u109 Z2421 109),(R Z7083 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3716⟩,⟨⟨Z499,(R Z5261 u42 42),Z499,Z499⟩,⟨(R u29 Z1505 29),Z6424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2628,(R (R Z7421 u16 16) u80 80),Z2628,Z2628⟩,(R Z4051 u14 14)⟩,⟨⟨Z714,(R Z5616 u100 100),Z714,Z714⟩,⟨Z1789,Z6602,Z1789,Z1789⟩,⟨(R u124 Z3028 124),Z7515,(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4442 u42 42)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4828 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z6070,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2199,Z6839,Z2199,Z2199⟩,⟨Z3395,Z7734,Z3395,Z3395⟩⟩,⟨⟨Z343,(R (R Z5092 u14 14) u100 100),Z343,Z343⟩,⟨(R u91 Z1394 91),(R (R Z6300 u16 16) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u113 Z2507 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3814⟩,⟨⟨(R u91 Z541 91),Z5420,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1569 29),(R Z6470 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u120 Z2776 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4123 u14 14)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5746 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,Z6664,Z1829,Z1829⟩,⟨(R u124 Z3086 124),Z7565,(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4656 u42 42) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z5954,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1963,Z6769,Z1963,Z1963⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7622,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4906 u14 14),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1200,Z6136,Z1200,Z1200⟩,⟨Z2251,Z6861,Z2251,Z2251⟩,⟨Z3542,Z7772,Z3542,Z3542⟩⟩,⟨⟨Z380,(R (R Z5156 u14 14) u100 100),Z380,Z380⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z6342 u16 16) u80 80),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u49 Z2532 49),Z7313,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3880⟩,⟨⟨Z574,(R Z5480 u38 38),Z574,Z574⟩,⟨(R (R Z1653 u80 80) u88 88),Z6520,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2883 120),(R (R Z7467 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4758 u14 14) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1005 20),Z5994,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z6792 u16 16) u80 80),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3264,(R Z7654 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z284,Z4965,Z284,Z284⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6202,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2320 109),(R Z6975 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3637⟩,⟨⟨Z455,(R Z5225 u100 100),Z455,Z455⟩,⟨(R u93 Z1491 93),Z6386,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2589 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4011 u100 100)⟩,⟨⟨Z606,(R (R Z5567 u42 42) u48 48),Z606,Z606⟩,⟨(R Z1735 u38 38),Z6572,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7494,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨Z88,(R Z4803 u100 100),Z88,Z88⟩,⟨Z1101,Z6032,Z1101,Z1101⟩,⟨Z2171,(R Z6818 u88 88),Z2171,Z2171⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z5024 u38 38) u48 48),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1350,Z6260,Z1350,Z1350⟩,⟨Z2467,Z7100,Z2467,Z2467⟩,Z3726⟩,⟨⟨Z503,(R Z5271 u100 100),Z503,Z503⟩,⟨(R u93 Z1528 93),Z6434,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2681,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2681,Z2681⟩,(R Z4082 u100 100)⟩,⟨⟨(R Z722 u110 110),(R Z5646 u48 48),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1815 u100 100),Z6614,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7525,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩,(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z6084,Z1148,Z1148⟩,⟨Z2217,Z6843,Z2217,Z2217⟩,⟨Z3420,Z7739,Z3420,Z3420⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5097 u14 14) u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1406 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u113 Z2511 113),Z7240,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3842⟩,⟨⟨Z545,Z5430,Z545,Z545⟩,⟨(R u93 Z1583 93),(R Z6478 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u39 Z2804 39),(R (R Z7447 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R Z4148 u14 14)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5760 u38 38) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z6690,Z1833,Z1833⟩,⟨(R u124 Z3090 124),(R Z7571 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R (R Z4564 u42 42) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4676 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z993 20),(R (R Z5970 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1974 u110 110),Z6774,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7634 u88 88),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4915 u14 14),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1206 20),Z6146,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u124 Z2271 124),Z6868,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3594,Z7776,Z3594,Z3594⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5173 u14 14) u42 42) u48 48),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u124 Z1455 124),Z6350,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2552 113),(R Z7342 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3886⟩,⟨⟨Z581,(R Z5502 u48 48),Z581,Z581⟩,⟨(R (R Z1657 u80 80) u88 88),Z6538,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7473 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,(R Z4226 u42 42)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1009 20),Z6004,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u120 Z2076 120),Z6797,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3296 124),(R Z7666 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z288,Z4978,Z288,Z288⟩,⟨Z1316,Z6220,Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3644⟩,⟨⟨Z486,(R Z5230 u48 48),Z486,Z486⟩,⟨(R u93 Z1495 93),(R Z6404 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4016 u38 38)⟩,⟨⟨(R Z614 u80 80),(R Z5580 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1756,Z6580,Z1756,Z1756⟩,⟨(R u124 Z2987 124),Z7500,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4351 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4808 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨(R Z2183 u110 110),(R Z6822 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3335,Z7696,Z3335,Z3335⟩⟩,⟨⟨(R u39 Z310 39),Z5046,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1355,Z6270,Z1355,Z1355⟩,⟨(R (R Z2483 u80 80) u110 110),Z7138,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3765⟩,⟨⟨Z508,(R Z5279 u38 38),Z508,Z508⟩,⟨(R u93 Z1534 93),(R Z6452 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2731,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2731,Z2731⟩,(R Z4094 u42 42)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5712 u48 48) u100 100),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1821,Z6628,Z1821,Z1821⟩,⟨(R u91 Z3041 91),Z7538,(R u91 Z3041 91),(R u91 Z3041 91)⟩,(R Z4520 u38 38)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4859 u38 38) u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1167,Z6106,Z1167,Z1167⟩,⟨Z2229,Z6848,Z2229,Z2229⟩,⟨Z3437,Z7743,Z3437,Z3437⟩⟩,⟨⟨Z354,(R Z5109 u14 14),Z354,Z354⟩,⟨(R u91 Z1410 91),(R (R Z6316 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u113 Z2515 113),Z7266,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3849⟩,⟨⟨Z551,(R Z5438 u48 48),Z551,Z551⟩,⟨(R u93 Z1593 93),(R Z6486 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2818 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4155 u14 14) u38 38)⟩,⟨⟨Z926,(R (R Z5774 u48 48) u100 100),Z926,Z926⟩,⟨Z1837,(R Z6736 u88 88),Z1837,Z1837⟩,⟨(R u124 Z3094 124),Z7587,(R u124 Z3094 124),(R u124 Z3094 124)⟩,(R Z4588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4707 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z997 20),Z5978,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u39 Z1984 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z3234 u47 47) u61 61),(R Z7642 u88 88),(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨Z250,(R Z4928 u38 38),Z250,Z250⟩,⟨(R u20 Z1213 20),Z6156,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u124 Z2278 124),Z6875,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3616,Z7786,Z3616,Z3616⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5209,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6360,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2556 113),Z7354,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3978 u14 14)⟩,⟨⟨(R Z591 u16 16),(R Z5533 u38 38),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6546,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2895 49),(R (R Z7482 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4235 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4774 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z6014,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),Z6803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3300,(R Z7671 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z292,Z5006,Z292,Z292⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨(R u109 Z2409 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3656⟩,⟨⟨Z492,(R Z5240 u42 42),Z492,Z492⟩,⟨(R u93 Z1499 93),Z6414,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2615 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4031 u48 48)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5607,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1762 u100 100),Z6590,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z3020 u60 60),(R Z7506 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4819 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1119,(R Z6056 u88 88),Z1119,Z1119⟩,⟨(R Z2188 u110 110),Z6830,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3352,Z7705,Z3352,Z3352⟩⟩,⟨⟨Z331,(R (R Z5066 u14 14) u42 42),Z331,Z331⟩,⟨Z1359,Z6288,Z1359,Z1359⟩,⟨(R u49 Z2495 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3793⟩,⟨⟨Z512,(R Z5298 u48 48),Z512,Z512⟩,⟨(R u29 Z1556 29),(R Z6462 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u120 Z2763 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4104 u48 48)⟩,⟨⟨(R Z773 u80 80),(R (R Z5720 u38 38) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1825,Z6652,Z1825,Z1825⟩,⟨(R u124 Z3081 124),Z7550,(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4532⟩⟩,⟨⟨⟨Z163,(R Z4870 u38 38),Z163,Z163⟩,⟨Z1186,Z6114,Z1186,Z1186⟩,⟨Z2233,Z6853,Z2233,Z2233⟩,⟨Z3464,Z7747,Z3464,Z3464⟩⟩,⟨⟨Z363,(R (R Z5138 u14 14) u100 100),Z363,Z363⟩,⟨(R u20 Z1424 20),(R (R Z6324 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2521 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3857⟩,⟨⟨(R u91 Z557 91),(R Z5459 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1624,Z6496,Z1624,Z1624⟩,⟨(R u120 Z2867 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4167 u14 14)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5797 u38 38) u42 42) u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3098 124),Z7604,(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R (R Z4602 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4651 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z962 u27 27),(R (R Z5838 u42 42) u48 48),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1957,Z6759,Z1957,Z1957⟩,⟨(R u124 Z3103 124),Z7614,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4889 u48 48),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1197 u88 88),Z6126,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2240,Z6858,Z2240,Z2240⟩,⟨Z3512,Z7769,Z3512,Z3512⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5150 u14 14) u42 42) u100 100),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1442 91),(R (R Z6334 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u49 Z2528 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩,⟨⟨Z568,(R (R Z5474 u38 38) u42 42),Z568,Z568⟩,⟨(R Z1631 u16 16),Z6508,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u120 Z2874 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R Z4187 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4746 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1002 20),Z5988,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R Z6787 u16 16) u80 80),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨Z3260,(R Z7651 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z277,(R Z4956 u100 100),Z277,Z277⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6192,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2290 u100 100),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3632,Z7807,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z440 65),(R Z5217 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z6378,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3998⟩,⟨⟨Z600,(R (R Z5546 u48 48) u100 100),Z600,Z600⟩,⟨Z1712,Z6560,Z1712,Z1712⟩,⟨Z2946,(R (R Z7488 u16 16) u80 80),Z2946,Z2946⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z6026,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2164,Z6812,Z2164,Z2164⟩,⟨Z3318,(R Z7684 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z298,(R (R Z5016 u48 48) u100 100),Z298,Z298⟩,⟨Z1344,Z6252,Z1344,Z1344⟩,⟨(R u109 Z2424 109),Z7086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3719⟩,⟨⟨Z500,Z5262,Z500,Z500⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6426,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7422 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4056⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5620 u38 38) u48 48),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6604,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7516,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4829 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z6078,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,Z6840,Z2209,Z2209⟩,⟨Z3397,Z7735,Z3397,Z3397⟩⟩,⟨⟨Z347,(R (R Z5093 u14 14) u38 38),Z347,Z347⟩,⟨(R u91 Z1395 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u113 Z2508 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3816⟩,⟨⟨Z542,(R Z5422 u38 38),Z542,Z542⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6472 u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2785 u126 126),(R (R Z7444 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4130 u14 14)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5754 u38 38) u42 42) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,Z6668,Z1830,Z1830⟩,⟨(R u124 Z3087 124),(R Z7567 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩,(R (R Z4555 u38 38) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4671 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z990 20),Z5960,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1969,Z6770,Z1969,Z1969⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7629,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4910 u14 14),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),Z6138,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6862,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3564,Z7773,Z3564,Z3564⟩⟩,⟨⟨Z383,(R (R (R Z5158 u14 14) u38 38) u42 42),Z383,Z383⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z6344 u16 16) u80 80),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u113 Z2549 113),Z7314,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩,⟨⟨Z575,(R (R Z5489 u42 42) u48 48),Z575,Z575⟩,⟨(R Z1654 u88 88),Z6524,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2887 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4759 u14 14) u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1006 20),Z5996,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u120 Z2070 120),Z6793,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z3268 62),(R Z7659 u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z285,(R Z4969 u100 100),Z285,Z285⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6208,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2321 109),Z7017,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3639⟩,⟨⟨Z459,(R Z5226 u38 38),Z459,Z459⟩,⟨(R u93 Z1492 93),Z6392,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4012 u100 100)⟩,⟨⟨Z611,(R Z5571 u42 42),Z611,Z611⟩,⟨(R Z1736 u42 42),Z6574,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2975 124),Z7495,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4804 u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,Z6034,Z1102,Z1102⟩,⟨Z2176,(R Z6819 u88 88),Z2176,Z2176⟩,⟨Z3326,Z7689,Z3326,Z3326⟩⟩,⟨⟨(R u39 Z307 39),(R Z5028 u38 38),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1352,Z6262,Z1352,Z1352⟩,⟨Z2469,Z7106,Z2469,Z2469⟩,Z3729⟩,⟨⟨Z504,(R (R Z5272 u48 48) u100 100),Z504,Z504⟩,⟨(R u93 Z1529 93),Z6436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2682 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4084 u100 100)⟩,⟨⟨Z724,(R (R Z5708 u38 38) u100 100),Z724,Z724⟩,⟨(R Z1817 u103 103),Z6616,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z3033 124),Z7530,(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4850 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z6086,Z1154,Z1154⟩,⟨Z2219,Z6845,Z2219,Z2219⟩,⟨Z3422,Z7740,Z3422,Z3422⟩⟩,⟨⟨(R Z351 u103 103),(R Z5101 u14 14),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1407 91),(R (R Z6310 u16 16) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u113 Z2512 113),Z7257,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3843⟩,⟨⟨(R u91 Z546 91),Z5432,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6480 u88 88),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u39 Z2807 39),(R (R Z7448 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4150 u14 14) u100 100)⟩,⟨⟨Z883,(R (R Z5768 u42 42) u100 100),Z883,Z883⟩,⟨Z1834,(R (R Z6716 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u124 Z3091 124),(R Z7572 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R (R Z4571 u48 48) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z994 20),(R (R Z5972 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1975 u110 110),(R (R Z6779 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3211,(R Z7635 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4916 u14 14) u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1207 20),Z6148,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2272,Z6869,Z2272,Z2272⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z5178 u14 14) u48 48),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 Z1458 124),(R Z6354 u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2553 113),Z7344,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3887⟩,⟨⟨Z585,Z5510,Z585,Z585⟩,⟨(R (R Z1658 u80 80) u88 88),Z6540,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7474 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,(R Z4227 u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4770,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1010 20),Z6006,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6799,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z3297 124),(R Z7667 u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z289,(R Z4986 u48 48),Z289,Z289⟩,⟨Z1321,Z6224,Z1321,Z1321⟩,⟨(R u109 Z2325 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3647⟩,⟨⟨Z488,Z5234,Z488,Z488⟩,⟨(R u93 Z1496 93),Z6406,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4022 u42 42)⟩,⟨⟨Z615,(R Z5599 u38 38),Z615,Z615⟩,⟨(R Z1759 u100 100),Z6584,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u124 Z2988 124),(R Z7501 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z6050,Z1111,Z1111⟩,⟨(R Z2184 u110 110),(R Z6823 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3337,Z7697,Z3337,Z3337⟩⟩,⟨⟨(R u39 Z320 39),(R Z5050 u48 48),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1356,Z6272,Z1356,Z1356⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7173 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3767⟩,⟨⟨Z509,(R (R Z5280 u38 38) u48 48),Z509,Z509⟩,⟨(R Z1552 u126 126),(R Z6456 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2734,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2734,Z2734⟩,(R Z4095 u42 42)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5716 u100 100),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1822,Z6632,Z1822,Z1822⟩,⟨(R u91 Z3044 91),Z7546,(R u91 Z3044 91),(R u91 Z3044 91)⟩,(R Z4526 u42 42)⟩⟩,⟨⟨⟨Z159,(R (R Z4861 u42 42) u100 100),Z159,Z159⟩,⟨Z1169,Z6108,Z1169,Z1169⟩,⟨Z2230,Z6849,Z2230,Z2230⟩,⟨Z3460,Z7744,Z3460,Z3460⟩⟩,⟨⟨Z356,(R (R Z5110 u14 14) u48 48),Z356,Z356⟩,⟨(R u91 Z1411 91),(R (R Z6318 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u113 Z2516 113),Z7277,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3850⟩,⟨⟨(R u91 Z554 91),(R Z5455 u38 38),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1594 93),(R Z6490 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2820 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R (R Z4156 u14 14) u38 38)⟩,⟨⟨Z927,(R Z5778 u100 100),Z927,Z927⟩,⟨Z1838,Z6740,Z1838,Z1838⟩,⟨(R u124 Z3095 124),Z7590,(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R (R Z4594 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4708 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z998 20),Z5980,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u39 Z1987 39),(R (R Z6783 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z3235 u47 47) u61 61),(R Z7643 u88 88),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨Z259,(R Z4930 u42 42),Z259,Z259⟩,⟨Z1215,Z6164,Z1215,Z1215⟩,⟨(R u124 Z2280 124),Z6877,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3617,Z7797,Z3617,Z3617⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5211,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z6362,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2557 113),Z7362,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3982⟩,⟨⟨Z593,Z5536,Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2908 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4236 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4775 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),Z6016,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2121 109),Z6805,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7672 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z293,(R Z5007 u48 48),Z293,Z293⟩,⟨Z1328,Z6242,Z1328,Z1328⟩,⟨(R u109 Z2411 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3680⟩,⟨⟨Z496,(R Z5242 u48 48),Z496,Z496⟩,⟨(R u29 Z1501 29),Z6416,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2616 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4032 u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5610 u42 42) u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1763,Z6592,Z1763,Z1763⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7509 u88 88),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩,(R Z4403 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z6058,Z1140,Z1140⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨Z332,(R Z5067 u14 14),Z332,Z332⟩,⟨(R u91 Z1388 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u49 Z2496 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3794⟩,⟨⟨Z519,Z5302,Z519,Z519⟩,⟨(R u29 Z1557 29),(R Z6464 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u120 Z2764 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4119⟩,⟨⟨(R Z774 u80 80),(R (R Z5733 u42 42) u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1826,Z6656,Z1826,Z1826⟩,⟨(R u124 Z3083 124),Z7551,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4534 u48 48)⟩⟩,⟨⟨⟨Z172,(R (R Z4871 u38 38) u48 48),Z172,Z172⟩,⟨Z1187,Z6118,Z1187,Z1187⟩,⟨Z2236,Z6854,Z2236,Z2236⟩,⟨Z3465,Z7748,Z3465,Z3465⟩⟩,⟨⟨Z365,(R (R Z5141 u14 14) u42 42),Z365,Z365⟩,⟨Z1425,(R (R Z6326 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u49 Z2523 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩,⟨⟨(R u91 Z558 91),Z5463,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1627 u16 16),Z6498,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 Z2868 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R (R Z4170 u14 14) u48 48)⟩,⟨⟨(R Z932 u84 84),(R (R Z5801 u38 38) u42 42),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1920 u103 103),Z6754,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z3099 124),Z7605,(R u124 Z3099 124),(R u124 Z3099 124)⟩,(R (R Z4603 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4652 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R (R Z5846 u42 42) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1960,(R (R Z6764 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u124 Z3104 124),Z7617,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4893,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1198 u88 88),Z6128,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2241,Z6859,Z2241,Z2241⟩,⟨Z3528,Z7770,Z3528,Z3528⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z5151 u14 14) u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R (R Z6336 u16 16) u80 80),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u49 Z2530 49),Z7307,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3875⟩,⟨⟨Z569,(R Z5475 u38 38),Z569,Z569⟩,⟨(R Z1632 u16 16),Z6512,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u120 Z2877 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1003 20),Z5990,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2030,(R (R Z6790 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3261,(R Z7652 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z281,(R Z4957 u38 38),Z281,Z281⟩,⟨(R u93 Z1286 93),Z6198,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3633,Z7818,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z441 65),Z5222,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),Z6382,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4006⟩,⟨⟨Z601,(R Z5553 u38 38),Z601,Z601⟩,⟨(R (R Z1733 u38 38) u42 42),Z6568,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u62 Z2953 62),(R Z7489 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z6028,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2166,Z6813,Z2166,Z2166⟩,⟨Z3323,(R Z7686 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z299,(R Z5020 u100 100),Z299,Z299⟩,⟨Z1347,Z6256,Z1347,Z1347⟩,⟨(R Z2433 u103 103),Z7088,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3721⟩,⟨⟨Z501,(R Z5263 u48 48),Z501,Z501⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6428,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z4078⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z5633 u42 42) u48 48),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6606,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 Z3030 124),Z7521,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z6080,Z1146,Z1146⟩,⟨(R (R Z2210 u41 41) u47 47),Z6841,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3413,Z7736,Z3413,Z3413⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5095 u14 14) u42 42),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u91 Z1396 91),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u113 Z2509 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3823⟩,⟨⟨Z543,Z5425,Z543,Z543⟩,⟨(R u93 Z1581 93),(R Z6474 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2787,(R (R Z7445 u16 16) u80 80),Z2787,Z2787⟩,(R Z4134 u14 14)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5755 u38 38) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,Z6672,Z1831,Z1831⟩,⟨(R u124 Z3088 124),(R Z7568 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩,(R (R Z4556 u38 38) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4673 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z991 20),Z5964,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1971 u110 110),Z6771,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 Z3169 62),Z7631,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4911 u14 14) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z6140,Z1203,Z1203⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z6863,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨Z3589,Z7774,Z3589,Z3589⟩⟩,⟨⟨Z386,(R (R Z5159 u14 14) u38 38),Z386,Z386⟩,⟨Z1451,(R (R Z6346 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u113 Z2550 113),Z7318,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3884⟩,⟨⟨Z579,(R Z5494 u48 48),Z579,Z579⟩,⟨(R Z1655 u80 80),Z6534,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7469 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4762 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1007 20),Z5998,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2071,(R Z6794 u88 88),Z2071,Z2071⟩,⟨(R (R (R Z3289 u48 48) u56 56) u60 60),(R Z7660 u88 88),(R (R (R Z3289 u48 48) u56 56) u60 60),(R (R (R Z3289 u48 48) u56 56) u60 60)⟩⟩,⟨⟨Z286,(R Z4970 u38 38),Z286,Z286⟩,⟨(R u93 Z1299 93),Z6212,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),Z7057,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3641⟩,⟨⟨Z462,(R Z5228 u42 42),Z462,Z462⟩,⟨(R u93 Z1493 93),Z6394,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4014 u38 38)⟩,⟨⟨(R Z612 u80 80),(R Z5572 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6576,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u124 Z2976 124),Z7496,(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4806 u42 42),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1105,(R (R Z6042 u16 16) u80 80),Z1105,Z1105⟩,⟨Z2177,(R Z6820 u88 88),Z2177,Z2177⟩,⟨Z3328,Z7690,Z3328,Z3328⟩⟩,⟨⟨Z308,(R (R Z5037 u42 42) u48 48),Z308,Z308⟩,⟨Z1353,Z6264,Z1353,Z1353⟩,⟨Z2478,(R Z7111 u88 88),Z2478,Z2478⟩,Z3756⟩,⟨⟨Z506,(R Z5276 u100 100),Z506,Z506⟩,⟨(R u93 Z1531 93),Z6440,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2708 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4087 u38 38)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5710 u42 42) u100 100),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1819,Z6622,Z1819,Z1819⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7532,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩,(R Z4518 u38 38)⟩⟩,⟨⟨⟨Z139,Z4853,Z139,Z139⟩,⟨Z1155,Z6088,Z1155,Z1155⟩,⟨Z2223,Z6846,Z2223,Z2223⟩,⟨Z3430,Z7741,Z3430,Z3430⟩⟩,⟨⟨(R Z352 u103 103),(R Z5104 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1408 91),(R (R Z6312 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u113 Z2513 113),Z7259,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3847⟩,⟨⟨(R u91 Z548 91),(R Z5433 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6482 u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u120 Z2815 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4152 u14 14) u100 100)⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5769 u42 42) u48 48) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1835,Z6730,Z1835,Z1835⟩,⟨(R u124 Z3092 124),(R Z7577 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩,(R (R Z4572 u48 48) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z995 20),Z5974,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1976 u110 110),(R (R Z6780 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3216,(R Z7636 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z244,(R Z4920 u14 14),Z244,Z244⟩,⟨Z1209,Z6152,Z1209,Z1209⟩,⟨(R u124 Z2274 124),Z6873,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3614,Z7781,Z3614,Z3614⟩⟩,⟨⟨(R Z402 u88 88),(R Z5182 u14 14),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1468 29),(R Z6356 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2554 113),Z7345,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3974⟩,⟨⟨(R Z588 u16 16),(R Z5516 u48 48),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,Z6542,Z1659,Z1659⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1014 20),Z6008,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 Z2110 109),Z6800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z3298 120),(R Z7668 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z290,Z4990,Z290,Z290⟩,⟨Z1322,(R (R Z6234 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u109 Z2326 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3649⟩,⟨⟨Z489,(R Z5237 u100 100),Z489,Z489⟩,⟨(R u93 Z1497 93),Z6408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2613 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4026⟩,⟨⟨(R Z616 u80 80),(R Z5601 u42 42),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1760 u100 100),Z6586,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2997 u126 126),(R Z7503 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4815,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6052,Z1114,Z1114⟩,⟨(R Z2185 u110 110),(R Z6828 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨Z328,(R Z5058 u14 14),Z328,Z328⟩,⟨Z1357,Z6278,Z1357,Z1357⟩,⟨(R (R Z2485 u80 80) u110 110),Z7180,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3773⟩,⟨⟨Z510,(R (R Z5293 u42 42) u48 48),Z510,Z510⟩,⟨Z1553,(R Z6458 u88 88),Z1553,Z1553⟩,⟨(R u62 Z2752 62),(R (R Z7434 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,(R Z4102 u48 48)⟩,⟨⟨(R Z771 u80 80),(R (R Z5718 u38 38) u42 42),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1823,Z6644,Z1823,Z1823⟩,⟨(R u124 Z3079 124),Z7547,(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R Z4527 u42 42)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4863 u48 48) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1172,(R (R Z6110 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2231,Z6850,Z2231,Z2231⟩,⟨Z3462,Z7745,Z3462,Z3462⟩⟩,⟨⟨Z359,(R Z5121 u14 14),Z359,Z359⟩,⟨(R u91 Z1412 91),(R (R Z6320 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u113 Z2517 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3852⟩,⟨⟨(R u91 Z555 91),(R Z5457 u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1595 93),(R Z6492 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2822 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R (R Z4162 u14 14) u42 42)⟩,⟨⟨Z929,(R (R Z5782 u48 48) u100 100),Z929,Z929⟩,⟨Z1840,Z6741,Z1840,Z1840⟩,⟨(R u124 Z3096 124),Z7591,(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R (R Z4595 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4740,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z999 20),(R Z5982 u88 88),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u39 Z1996 39),(R (R Z6784 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7644 u88 88),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4932 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1218 20),(R (R Z6174 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2281,Z6880,Z2281,Z2281⟩,⟨Z3618,Z7798,Z3618,Z3618⟩⟩,⟨⟨Z406,(R Z5212 u100 100),Z406,Z406⟩,⟨(R u93 Z1485 93),Z6366,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2558 113),Z7364,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3983⟩,⟨⟨Z594,(R Z5537 u48 48),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2927 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4777 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z6020,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R Z6806 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7673 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z295,Z5011,Z295,Z295⟩,⟨Z1333,Z6244,Z1333,Z1333⟩,⟨(R u109 Z2412 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3684⟩,⟨⟨Z497,Z5246,Z497,Z497⟩,⟨(R u29 Z1502 29),Z6418,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2617 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4046⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5611 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z6596,Z1765,Z1765⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7511 u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩,(R Z4404 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4821 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z6062,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2197,Z6833,Z2197,Z2197⟩,⟨Z3375,Z7722,Z3375,Z3375⟩⟩,⟨⟨Z334,(R (R Z5068 u14 14) u48 48),Z334,Z334⟩,⟨(R u91 Z1391 91),(R (R Z6296 u16 16) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u49 Z2505 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3799⟩,⟨⟨(R Z536 u27 27),(R Z5306 u48 48),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1567 29),(R Z6466 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u120 Z2772 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4120⟩,⟨⟨Z776,(R Z5738 u48 48),Z776,Z776⟩,⟨Z1827,Z6658,Z1827,Z1827⟩,⟨(R u124 Z3084 124),Z7552,(R u124 Z3084 124),(R u124 Z3084 124)⟩,(R Z4535 u48 48)⟩⟩,⟨⟨⟨Z178,(R Z4875 u38 38),Z178,Z178⟩,⟨Z1193,Z6120,Z1193,Z1193⟩,⟨Z2237,Z6855,Z2237,Z2237⟩,⟨Z3467,Z7749,Z3467,Z3467⟩⟩,⟨⟨Z369,(R Z5142 u14 14),Z369,Z369⟩,⟨(R u20 Z1427 20),(R (R Z6328 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u49 Z2524 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩,⟨⟨Z560,(R (R Z5464 u38 38) u100 100),Z560,Z560⟩,⟨Z1628,Z6500,Z1628,Z1628⟩,⟨(R u120 Z2869 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4171 u14 14) u48 48)⟩,⟨⟨(R Z933 u84 84),(R (R Z5802 u38 38) u48 48),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1951,Z6755,Z1951,Z1951⟩,⟨(R u124 Z3100 124),Z7611,(R u124 Z3100 124),(R u124 Z3100 124)⟩,(R (R Z4604 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4655 u42 42) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),(R Z5856 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1962,Z6765,Z1962,Z1962⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7618,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4897 u48 48),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1199 u88 88),Z6132,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2242,Z6860,Z2242,Z2242⟩,⟨Z3540,Z7771,Z3540,Z3540⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5152 u14 14) u48 48) u100 100),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1445 91),(R (R Z6338 u16 16) u80 80),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u49 Z2531 49),Z7311,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3879⟩,⟨⟨Z573,(R (R Z5476 u38 38) u48 48),Z573,Z573⟩,⟨Z1645,Z6518,Z1645,Z1645⟩,⟨(R u120 Z2878 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4753 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1004 20),Z5992,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z2037 39),(R (R Z6791 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3263,(R Z7653 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z282,(R Z4961 u48 48),Z282,Z282⟩,⟨(R u93 Z1287 93),Z6200,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3635⟩,⟨⟨(R u65 Z447 65),Z5224,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z6384,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2586 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4010 u100 100)⟩,⟨⟨Z605,(R (R Z5554 u38 38) u48 48),Z605,Z605⟩,⟨(R (R Z1734 u38 38) u42 42),Z6570,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u62 Z2964 62),Z7490,(R u62 Z2964 62),(R u62 Z2964 62)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4802,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6030,Z1095,Z1095⟩,⟨Z2170,Z6817,Z2170,Z2170⟩,⟨Z3324,(R Z7687 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z300,(R Z5023 u38 38),Z300,Z300⟩,⟨Z1348,Z6258,Z1348,Z1348⟩,⟨Z2466,(R Z7095 u88 88),Z2466,Z2466⟩,Z3724⟩,⟨⟨Z502,(R (R Z5268 u38 38) u100 100),Z502,Z502⟩,⟨(R u93 Z1527 93),Z6430,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z4080⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5638 u48 48),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6608,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z3031 124),Z7524,(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4833 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z6082,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2211 u41 41) u47 47),Z6842,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩,⟨⟨(R Z349 u103 103),(R Z5096 u14 14),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u91 Z1400 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u113 Z2510 113),(R Z7237 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩,⟨⟨(R u91 Z544 91),(R Z5426 u48 48),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1582 93),(R Z6476 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u39 Z2801 39),(R (R Z7446 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R Z4146 u14 14)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5756 u38 38) u48 48) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z6676,Z1832,Z1832⟩,⟨(R u124 Z3089 124),(R Z7569 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩,(R (R Z4562 u42 42) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4675 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z992 20),Z5966,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1972 u110 110),Z6773,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u46 Z3170 46) 62),(R Z7633 u88 88),(R u62 (R u46 Z3170 46) 62),(R u62 (R u46 Z3170 46) 62)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4912 u14 14) u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1204,Z6144,Z1204,Z1204⟩,⟨Z2269,Z6864,Z2269,Z2269⟩,⟨Z3591,Z7775,Z3591,Z3591⟩⟩,⟨⟨Z392,(R (R (R Z5160 u14 14) u38 38) u48 48),Z392,Z392⟩,⟨(R u124 Z1452 124),(R (R Z6348 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2551 113),(R Z7336 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3885⟩,⟨⟨Z580,Z5498,Z580,Z580⟩,⟨(R (R Z1656 u80 80) u88 88),Z6536,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7472 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R Z4219 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4763 u14 14) u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1008 20),Z6002,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u120 Z2072 120),Z6795,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7661 u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z287,(R Z4974 u48 48),Z287,Z287⟩,⟨Z1307,Z6218,Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3642⟩,⟨⟨(R Z483 u42 42),Z5229,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1494 93),(R Z6402 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4015 u38 38)⟩,⟨⟨(R Z613 u80 80),Z5576,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1755,Z6578,Z1755,Z1755⟩,⟨(R u124 Z2986 124),Z7498,(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4807,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z6046,Z1107,Z1107⟩,⟨Z2182,(R Z6821 u88 88),Z2182,Z2182⟩,⟨Z3333,Z7691,Z3333,Z3333⟩⟩,⟨⟨(R u39 Z309 39),(R Z5042 u48 48),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1354,Z6268,Z1354,Z1354⟩,⟨(R Z2482 u110 110),(R Z7117 u88 88),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3763⟩,⟨⟨Z507,(R (R Z5278 u38 38) u42 42),Z507,Z507⟩,⟨(R u93 Z1532 93),(R Z6450 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2719 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4088 u38 38)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5711 u100 100),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1820,Z6626,Z1820,Z1820⟩,⟨(R u124 (R u91 Z3035 91) 124),Z7537,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩,(R Z4519 u38 38)⟩⟩,⟨⟨⟨Z141,(R Z4854 u48 48),Z141,Z141⟩,⟨Z1158,Z6090,Z1158,Z1158⟩,⟨Z2224,Z6847,Z2224,Z2224⟩,⟨Z3434,Z7742,Z3434,Z3434⟩⟩,⟨⟨Z353,(R (R Z5105 u14 14) u100 100),Z353,Z353⟩,⟨(R u91 Z1409 91),(R (R Z6314 u16 16) u80 80),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u113 Z2514 113),Z7265,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3848⟩,⟨⟨(R u91 Z550 91),(R Z5436 u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z6484 u88 88),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u120 Z2817 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R (R Z4154 u14 14) u38 38)⟩,⟨⟨Z908,(R (R Z5773 u42 42) u100 100),Z908,Z908⟩,⟨Z1836,(R (R Z6733 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u124 Z3093 124),Z7582,(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4587 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4706 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z996 20),Z5976,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u39 Z1983 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3233 u61 61),(R Z7637 u88 88),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z247,(R Z4927 u100 100),Z247,Z247⟩,⟨(R u20 Z1212 20),Z6154,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2275,Z6874,Z2275,Z2275⟩,⟨Z3615,Z7782,Z3615,Z3615⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5186 u14 14) u48 48),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1477 29),Z6358,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2555 113),Z7353,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3976⟩,⟨⟨(R Z590 u16 16),Z5520,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6544,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2893,(R (R Z7481 u16 16) u80 80),Z2893,Z2893⟩,(R Z4234 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1015 20),Z6012,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u109 Z2115 109),Z6801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z3299 120),(R Z7669 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z291,(R Z5003 u38 38),Z291,Z291⟩,⟨Z1323,(R (R Z6236 u16 16) u80 80),Z1323,Z1323⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7073 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3652⟩,⟨⟨Z491,(R Z5238 u38 38),Z491,Z491⟩,⟨(R u93 Z1498 93),Z6412,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4027⟩,⟨⟨(R Z617 u80 80),(R Z5603 u48 48),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1761 u100 100),Z6588,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2999,(R Z7505 u88 88),Z2999,Z2999⟩,(R Z4386 u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4816 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R Z6054 u88 88),Z1117,Z1117⟩,⟨(R Z2187 u110 110),Z6829,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3351,Z7704,Z3351,Z3351⟩⟩,⟨⟨Z329,(R (R Z5063 u14 14) u100 100),Z329,Z329⟩,⟨Z1358,Z6280,Z1358,Z1358⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3774⟩,⟨⟨Z511,(R Z5297 u42 42),Z511,Z511⟩,⟨(R u29 Z1555 29),(R Z6460 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7435 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4103 u48 48)⟩,⟨⟨(R Z772 u80 80),(R Z5719 u38 38),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1824,Z6650,Z1824,Z1824⟩,⟨(R u124 Z3080 124),Z7548,(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4528 u42 42)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4869 u38 38) u42 42),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1173,(R (R Z6112 u16 16) u80 80),Z1173,Z1173⟩,⟨Z2232,Z6851,Z2232,Z2232⟩,⟨Z3463,Z7746,Z3463,Z3463⟩⟩,⟨⟨Z360,(R (R Z5122 u14 14) u48 48),Z360,Z360⟩,⟨Z1413,(R (R Z6322 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u113 Z2519 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩,⟨⟨Z556,Z5458,Z556,Z556⟩,⟨Z1606,Z6494,Z1606,Z1606⟩,⟨(R Z2839 u103 103),(R (R Z7456 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4163 u14 14) u42 42)⟩,⟨⟨(R Z930 u84 84),(R (R Z5796 u38 38) u42 42),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1905 109),Z6747,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z3097 124),Z7596,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4599 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4741 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1000 20),(R Z5984 u88 88),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R Z6785 u16 16) u80 80),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨Z3258,(R Z7645 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z275,Z4936,Z275,Z275⟩,⟨Z1254,Z6180,Z1254,Z1254⟩,⟨(R u124 Z2284 124),Z6882,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3619,Z7802,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z408 1),(R Z5215 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z6368,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),Z7370,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3990⟩,⟨⟨Z595,Z5541,Z595,Z595⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6554,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2933 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z6022,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),Z6807,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3309 124),(R Z7674 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z296,(R (R Z5012 u38 38) u100 100),Z296,Z296⟩,⟨Z1335,(R Z6246 u88 88),Z1335,Z1335⟩,⟨(R u109 Z2420 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3691⟩,⟨⟨Z498,(R Z5259 u38 38),Z498,Z498⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6420,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2626,(R (R Z7420 u16 16) u80 80),Z2626,Z2626⟩,(R Z4050 u14 14)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5612 u48 48) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1770 39),Z6600,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z3026 124),Z7513,(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z6066,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,Z6838,Z2198,Z2198⟩,⟨Z3378,Z7733,Z3378,Z3378⟩⟩,⟨⟨Z340,(R Z5091 u14 14),Z340,Z340⟩,⟨(R u91 Z1392 91),(R (R Z6298 u16 16) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u113 Z2506 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3813⟩,⟨⟨Z539,Z5418,Z539,Z539⟩,⟨(R u29 Z1568 29),(R Z6468 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u120 Z2773 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4122 u14 14)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5742,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6660,Z1828,Z1828⟩,⟨(R u124 Z3085 124),Z7556,(R u124 Z3085 124),(R u124 Z3085 124)⟩,(R Z4536 u48 48)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4884 u42 42) u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1195 u88 88),(R Z6122 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2238,Z6856,Z2238,Z2238⟩,⟨Z3495,Z7753,Z3495,Z3495⟩⟩,⟨⟨Z372,(R (R Z5143 u14 14) u48 48),Z372,Z372⟩,⟨(R u20 Z1430 20),(R (R Z6330 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u49 Z2525 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩,⟨⟨Z565,(R Z5467 u100 100),Z565,Z565⟩,⟨(R Z1629 u16 16),Z6502,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u120 Z2871 120),(R (R Z7460 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z934,(R Z5806 u38 38),Z934,Z934⟩,⟨Z1954,Z6756,Z1954,Z1954⟩,⟨(R u124 Z3101 124),Z7612,(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4619 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24205 ok24205)
