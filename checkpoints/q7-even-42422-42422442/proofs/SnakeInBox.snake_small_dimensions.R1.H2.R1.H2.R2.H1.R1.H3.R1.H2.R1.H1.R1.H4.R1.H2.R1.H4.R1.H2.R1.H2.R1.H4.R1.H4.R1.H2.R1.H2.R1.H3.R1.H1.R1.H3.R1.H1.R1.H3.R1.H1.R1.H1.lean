import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34144 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 918841538044854318) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 131954281152576) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004680) (lf 101164599672846) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004101) (lf 3457359) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025301) (lf 1144030866671910996) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843385361) (lf 8265060173910305767468) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 101166076067876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 3359103) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 1135007169977434128) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 9150666030031676768320) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576213) (lf 127557308317776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7822338307344378200092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (lf 1121531563521933496))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 1008906383028650038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712081641) (lf 82473304375316) (lf 16712081641) (lf 16712081641))) (node (node (lf 42333143965709) (lf 3440987) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 1134992876326060048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 8855301942174068244526) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 114360350015526) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087049461892) (lf 98966985670672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 1117004865827602448) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 9150548943038434689100) (lf 1810525) (lf 1810525)) (node (lf 9298262528114529304756) (lf 1900648) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282355879) (lf 13691805772) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 117659287601196) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 8781289767206029213708) (lf 7852597349) (lf 7852597349)) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474180087824) (lf 1080969471201927232) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 8707854107422429315212) (lf 138552693194836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 9003056024455457079316) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828892453707908) (lf 3342691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 17046683664) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 864790089736650804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107241) (lf 134152767569976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393673) (lf 131952334995472) (lf 3825393673) (lf 3825393673)) (node (lf 4362592311) (lf 1144052852273938448) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 9372063014101892137072) (lf 16980353237) (lf 16980353237)) (lf 140204444672215)) (node (node (lf 15637717129) (lf 16643981347) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 136351119769646) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 7674674273965792755724) (lf 16443547845) (lf 16443547845)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1008918477656555596) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 139654889193596) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 107762206408726) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140973577) (lf 3342711) (lf 1140973577) (lf 1140973577)) (node (lf 8120639541) (lf 1116988373152940048) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 7896107283534492270646) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 878301993364799516) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559225) (lf 7084324429206577840156) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 9002686722688942260232) (lf 1843297) (lf 1843297)) (lf 9372063017957162926262)) (node (node (lf 8633859947400709554314) (lf 900814494413422636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 109963377180726) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 129751768203276) (lf 16577798375) (lf 16577798375)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 1135002774548742190) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710789) (lf 112163608428616) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 7674737325460087685134) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1135039060579942512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901283135817486237712) (lf 9150548925446248644652) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438291535) (lf 129753378816036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 1080969471201902608) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 918844280381472840) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 135253889826896) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12148121765) (lf 12080144436) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 1144000075715428380) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351)) (lf 136905574121656))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 918839888039215168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 139651667968076) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 12080021520) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 9150503890549486485550) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1359910) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 105557613084688) (lf 5838659603) (lf 5838659603)) (node (lf 8389107741) (lf 131948912164880) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 1080980466318344270) (lf 6510321693) (lf 6510321693)) (node (lf 69827109511223) (lf 135256305746036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15503646887) (lf 14228414548) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 138550008840236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 81373255860236) (lf 7315693637) (lf 7315693637)) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 1135012667535679552) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 136353804124246) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429613) (lf 9076897043945958047764) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43433863553039) (lf 3342697) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076626847213796245654) (lf 900814488306286608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 8265042163909842763828) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 130854232637496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 153935386165256) (lf 138549404860432) (lf 153935386165256) (lf 153935386165256)) (node (lf 8523341879) (lf 100066027552796) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 7674476113383164837896) (lf 16980353181) (lf 16980353181)) (lf 136905775308983)) (node (node (lf 127554490237064) (lf 16912449603) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120453641) (lf 105565196386356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 116561319460942) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 7379508371979579588652) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 8781587010278994346006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 918833285130780688) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 1080963973643878454) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 64329148440629) (lf 114362497499206) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1835164) (lf 918841536836894748) (lf 1835164) (lf 1835164)) (node (lf 581699) (lf 783712102304301084) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 91268592222216) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 66528440393785)) (node (node (lf 7315234853) (lf 107213927071788) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 9002677718788222386190) (lf 16040911047) (lf 16040911047)) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 864790088998453300) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 114358739402766) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 10469212176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 9150666019036560490540) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 130852890460196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 89620666875920) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 918844280247222288) (lf 1466539) (lf 1466539)) (node (lf 1558297154291384394) (lf 9298113886230101524552) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 136905641074869) (lf 129756331606096) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15369412773) (lf 12886237248) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 95669054717996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 1711436585662906428))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 7583686701) (lf 105558351306816) (lf 7583686701) (lf 7583686701)) (node (lf 130306155323533) (lf 16107044942) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 108861583835156) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 13690830864) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309182611) (lf 9298167915131978907694) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 8560172056890246201400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145159) (lf 112155286855696) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 1080980466318344208) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 1135039055815114830) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260727) (lf 130857453863016) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416508069) (lf 14362894422) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520135) (lf 105564793733166) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 7674521151578461880332) (lf 6778560549) (lf 6778560549)) (lf 140204243271902))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1008916280780783688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 136354475212896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 91269531746326) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 3285391) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737953558581) (lf 1008900880973791248) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1080962874132250676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957392) (lf 114362363281476) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1279072873654419468) (lf 139651063988240) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114341567) (lf 10469621788) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 6789041405042750504968) (lf 8523620447) (lf 8523620447)) (lf 140204310323415)) (node (node (lf 1400875) (lf 17047249022) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 116560312827956) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 138551552344142) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 7896026213243641315372) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 134150485868566) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1116991671687872528) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 9150593966940080570422) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 130855172161606) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 1080971123422527516) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7527082315773431414812) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 101164197019656) (lf 15101305041) (lf 15101305041)) (lf 13872496543863466164280)) (node (node (lf 130303739125925) (lf 1008900885470511148) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 138550679928886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 8781325797102559870990) (lf 15503777959) (lf 15503777959)) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 1116999922052169780) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 139651399532616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 1163278) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 15944059559947) (lf 3490135) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 900805692213133328) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430988) (lf 8264952088618760306734) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773485231) (lf 107763280150566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 1597456) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 112155421147152) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1080976068271784012) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513108) (lf 129757942218856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 7305550241306580729868) (lf 1990819) (lf 1990819)) (lf 139104597409980))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 4362444817) (lf 963875884313002048) (lf 4362444817) (lf 4362444817)) (node (lf 8707854109071898132676) (lf 117661971955796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458493610) (lf 114359142055956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774704907278172292) (lf 3195235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669463) (lf 15033171984) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9372062977818008420398) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 8560226100085774745656) (lf 7584194665) (lf 7584194665))) (node (node (lf 963870385950048390) (lf 116553870237712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 1080987063388209168) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 8855446079352376918102) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 134156391448686) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637880999) (lf 16107044899) (lf 15637880999) (lf 15637880999)) (node (lf 1035937878814244998) (lf 116559910174766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (lf 1148553160883421374))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1135017070347386952) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 138554572243056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 101165136543766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11678113926) (lf 3178869) (lf 11678113926) (lf 11678113926)) (node (lf 66524816023607) (lf 864786790262095888) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 864791189248278582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 130855037943876) (lf 16443662547) (lf 16443662547))) (node (node (lf 12684861589) (lf 774708756574732316) (lf 12684861589) (lf 12684861589)) (node (lf 1144019871287656622) (lf 131951865233436) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321431) (lf 7674512142180183867400) (lf 15101321431) (lf 15101321431)) (lf 9372063017957968363734)) (node (node (lf 11611234443) (lf 819749701120606252) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 136351522422836) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 129751768203276) (lf 7986798663) (lf 7986798663)) (lf 3195149))) (node (node (node (lf 1140924421) (lf 3539277) (lf 1140924421) (lf 1140924421)) (node (lf 134702322573461) (lf 1080980471888609364) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 9298023798844391161900) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 130851950936086) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161436819) (lf 3441021) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 918834384642424848) (lf 16711688377) (lf 16711688377)) (node (lf 135804116066455) (lf 8855337980866691924032) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676543674628493180980) (lf 129755660517446) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1351843) (lf 1144021518205829148) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 7527136358968959959068) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (lf 136905775554745)) (node (node (lf 130304812884109) (lf 1135001675037114412) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 12885540928) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 7674593210272011567118) (lf 66528037642341) (lf 66528037642341)) (lf 3391773))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 107214061289518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 136352327729216) (lf 15772246155) (lf 15772246155)) (node (lf 13282196226605860044872) (lf 101164599672846) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 109960357789828) (lf 3178833) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915996881045) (lf 1135030264486920288) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192721) (lf 9150503889449974857772) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856700463) (lf 108862657576996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704491029) (lf 3383707) (lf 5704491029) (lf 5704491029)) (node (lf 417835) (lf 1144014369366392848) (lf 417835) (lf 417835)) (node (lf 1108007568553853078) (lf 9298239982621621616704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 129756331606096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927599370608674) (lf 11677491246) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 7896125283639350624284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 114358336749576) (lf 1990885) (lf 1990885)) (lf 136905708437688))) (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 1135014320695902262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082829) (lf 131955086458956) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145161) (lf 9002686729286012026900) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 3473755) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 1144000075715018768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 9150449847353957941294) (lf 7718215763) (lf 7718215763)) (node (lf 1144046262788374702) (lf 129753513033766) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957683957892) (lf 98960543219728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107765) (lf 1135019264605519888) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 9298122895628379537484) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040562678857908) (lf 134156257230956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11745419399) (lf 1335374) (lf 11745419399) (lf 11745419399)) (node (lf 47833655336967) (lf 123156845821996) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 9002650696090946486284) (lf 7047258181) (lf 7047258181)) (lf 1720444884563640414))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667130412) (lf 1080971125838446656) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 8707854109071898083468) (lf 139652204838996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 127553281785876) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 783720896249823248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509764628) (lf 9150449850652492824628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107217) (lf 135252279214136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825377289) (lf 131948912074768) (lf 3825377289) (lf 3825377289)) (node (lf 4362592303) (lf 94568469331996) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 5239505895649074839560) (lf 14832803997) (lf 14832803997)) (lf 140204444672183)) (node (node (lf 15637880969) (lf 16644333688) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 1008918479804039244) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 7084333445201925619756) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 108861718052886) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957263) (lf 3375481) (lf 5435957263) (lf 5435957263)) (node (lf 8120705081) (lf 1135002771930857488) (lf 8120705081) (lf 8120705081)) (node (lf 12618104422856248672326) (lf 9371846809433940754486) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1108019665060905138) (lf 129755526299716) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 990895282651824268) (lf 864780749122306076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115624304824) (lf 7379472334386467536924) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372058511608756486326)) (node (node (lf 1417261) (lf 900827139401121836) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 112162400469046) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 134149814779916) (lf 15638257863) (lf 15638257863)) (lf 3408145)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 1135014320159031342) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 13422411848) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 108861181181966) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1144046259834699888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 9371909854331165917228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826438291503) (lf 135250937036836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548459) (lf 1116998268757737488) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 8855355999663247949896) (lf 778323) (lf 778323)) (node (lf 139104933028021) (lf 1704016) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11611185285) (lf 12215148598) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 7896161312436369653788) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887)) (lf 2072701))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 918839882200670272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 14227767374) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535279146) (lf 101165002326036) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293049483) (lf 3408225) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957911) (lf 12214255632) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 9371864819434403758126) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 129753513033766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 109955995164688) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 136347495546896) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1008923970718318670) (lf 6241820749) (lf 6241820749)) (node (lf 66528440279127) (lf 1998964) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 139649520484396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 6789077436038792790028) (lf 7315693605) (lf 7315693605)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 3557187603) (lf 918844288233209928) (lf 3557187603) (lf 3557187603)) (node (lf 61028331806735) (lf 138552827412566) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 134150351650836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448974183116652550) (lf 3391851) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 918828887084204048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 7822338320538517733428) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 134152767569976) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153935386148872) (lf 138546787147792) (lf 153935386148872) (lf 153935386148872)) (node (lf 8523341871) (lf 105563585773596) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911)) (lf 140204310421719)) (node (node (lf 1044936279761125512) (lf 16913031292) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 109963242962996) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 108861046964236) (lf 7449944167) (lf 7449944167)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 117660831105102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192783) (lf 7527082324569524437036) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 114359276273686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389073414974177288) (lf 3473785) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136901614297269) (lf 98961281417232) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248573974) (lf 1116992771199713334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867109) (lf 114362497499206) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15033958556) (lf 107212853329948) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 8855220867485170778140) (lf 614467) (lf 614467)) (node (lf 193520556818512) (lf 91268592222216) (lf 193520556818512) (lf 193520556818512)) (lf 66528440295481)) (node (node (lf 7315234829) (lf 954857689941966892) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 123157516910646) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 6124994650483552600078) (lf 16040911015) (lf 16040911015)) (lf 3211543)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 918841538447507508) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 131954818023496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 127552879132686) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3408215) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 810733698323546128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 9298239971626505338924) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 134151425392676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626117) (lf 107212852920336) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466222563498) (lf 109956397858832) (lf 104466222563498) (lf 104466222563498)) (node (lf 1827037) (lf 9298122893429356281928) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 130855843250256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 98967589650476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (lf 1711436585126035516))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 4362461201) (lf 107215269249088) (lf 4362461201) (lf 4362461201)) (node (lf 130306960629957) (lf 16643981390) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 108861583835156) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 638992) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 9371954891426951331886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 108863999754296) (lf 7584211049) (lf 7584211049))) (node (node (lf 100065692762246) (lf 112163272884240) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058221) (lf 1117009263874179088) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1144046255204073550) (lf 6241755165) (lf 6241755165)) (node (lf 69826975162455) (lf 130857722298476) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11208532105) (lf 15033720928) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044231) (lf 109962840309806) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 82472767504396) (lf 15906709733) (lf 15906709733)) (lf 140204243271870))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 1080973869248479299) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 138553498501216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 8781397859094644441110) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597698182) (lf 3441009) (lf 9597698182) (lf 9597698182)) (node (lf 3825655861) (lf 1080958476085461008) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 7896161325630509187124) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506990739664) (lf 114362363281476) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1279072875734867988) (lf 10940022812) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12819292335) (lf 116558702215196) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 7674485120582419595272) (lf 6376054863) (lf 6376054863)) (lf 140204310323383)) (node (node (lf 3154485291) (lf 783720904101576748) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 117659824472116) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 9002947933666353479692) (lf 7986864231) (lf 7986864231)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 139651063988302) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 7527136367765052981292) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 135249997512726) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1135006070465789968) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 9371954895824997842998) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300533) (lf 134153707094086) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 1116982328255512604) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7896017197248293535772) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 8560117987306438590472) (lf 123709958095056) (lf 123709958095056)) (lf 1693419988264484920)) (node (node (lf 130303739125901) (lf 1080958479508570156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 139650191573046) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 9002686725987477143566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073)))) (node (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 131404458746023) (lf 1135014320561684532) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 13690847308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016101) (lf 130851414065166) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143932939) (lf 3539287) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424767508519) (lf 85767141687312) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430984) (lf 819750794927980590) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 108862791794726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 94568939094032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575901) (lf 954875276826345488) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 1144026463994495052) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 130857453863016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10846928735012479320070) (lf 13423370312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 7674485122781442850828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 139104597278908))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 7583834157) (lf 963875879145463872) (lf 7583834157) (lf 7583834157)) (node (lf 8117504253868195217548) (lf 123159530176596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 3228003) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617327796375) (lf 16107044880) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879364) (lf 7084369478396991160372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194641) (lf 114361557975096) (lf 7584194641) (lf 7584194641))) (node (node (lf 117659959222406) (lf 116561319460880) (lf 117659959222406) (lf 117659959222406)) (node (lf 16980091053) (lf 1135039055815114768) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (lf 136905775538391)) (node (node (lf 15637733513) (lf 16107462768) (lf 15637733513) (lf 15637733513)) (node (lf 8486466154191170060422) (lf 117659421818926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 112163272900684) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 8560117995003019984918) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 95662746484752) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269653250196) (lf 7896071254737473241142) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345237) (lf 783715955829489692) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 136349911810076) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 81372987424776) (lf 17114603743) (lf 17114603743)) (lf 9372063017957968363702)) (node (node (lf 15772000427) (lf 819749694678155308) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 138550545711156) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 135249326424076) (lf 7986798631) (lf 7986798631)) (lf 3244301))) (node (node (node (lf 4899086345) (lf 3359055) (lf 4899086345) (lf 4899086345)) (node (lf 103916265447589) (lf 1117009268907638868) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 7527172396562072010796) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 134150485868566) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 3473789) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1116998273120780468) (lf 100060793061392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553951430) (lf 1116998268757852224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 130855172161606) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 8855301932278463594524) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 7674737322161552801800) (lf 843843) (lf 843843)) (lf 136905775456441)) (node (node (lf 846771849111306380) (lf 1135014320024813612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 116561118134336) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 91268994875406) (lf 66528037642313) (lf 66528037642313)) (lf 3440925))))) (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 1080959579020197934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 138551351017536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196226605860028488) (lf 107761669537806) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 1117024662070427760) (lf 134702859460757) (lf 134702859460757)) (node (lf 101553901350691461298487368) (lf 1080958476085739564) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438324303) (lf 108862657576996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881738282) (lf 105558351282192) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778333) (lf 9372062987713613070400) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 130855843250256) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10773348923200854310916) (lf 13087653934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 9150503880653881835548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 1121531563521933496))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 1071952929991475342) (lf 1144014371850010678) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871749) (lf 136353133035596) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016073) (lf 9002758786880050085908) (lf 16712016073) (lf 16712016073))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104703966975552176150) (lf 11543085072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151123) (lf 8855337970971087274030) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788341934) (lf 130853024677926) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954862087519248516) (lf 100066497314832) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 1144026463994478608) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 8855446073854818779212) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 1933420) (lf 2023543) (lf 2023543))) (node (node (lf 15503581351) (lf 639043) (lf 15503581351) (lf 15503581351)) (node (lf 56630151012359) (lf 131952938975276) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149)) (lf 1720444884563640382))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862459154448) (lf 1116998271643877440) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 44535523139655) (lf 123159664394326) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 9003074038853966594068) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43431850270731) (lf 3211625) (lf 43431850270731) (lf 43431850270731)) (node (lf 9076653869361651925158) (lf 810742494416699408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 7527172400960118521908) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1507384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 153933104447496) (lf 131954482479120) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 6789032397843495747592) (lf 16980353229) (lf 16980353229)) (lf 136905775440087)) (node (node (lf 101166211170440) (lf 16643981379) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 1080976073842098252) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 8855220876281263800364) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 108861718052886) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 11511308769138242404404) (lf 1144009971319816208) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12617996332616565440534) (lf 9150503894947532996662) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 15101075613) (lf 878307490923020316) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 7895981168451274506268) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 7231862342004387381256) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2039929)) (node (node (lf 3020251173) (lf 918828892922937388) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 12214452278) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 135249326424076) (lf 15638257831) (lf 15638257831)) (lf 3457297)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 1144021519413788718) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 114358739402766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3490133) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1135043458626453624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8855446056262632734764) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438094895) (lf 1343524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 1135012667535654928) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 954873077803106376) (lf 778315) (lf 778315)) (node (lf 136905641205973) (lf 127557308317776) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15369347237) (lf 12214362166) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 8855401011470265925660) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1114120) (lf 1892547) (lf 1892547)) (lf 1711436585663037532))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 4362461229) (lf 918841539252813888) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323589) (lf 14362001486) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 3440993) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669491) (lf 12885426192) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 1116988373153202222) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 7674728341350577111096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044238822162438) (lf 109964249595920) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 138546787237904) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1080981565829988430) (lf 8389369941) (lf 8389369941)) (node (lf 66528440148023) (lf 2015350) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005875364007) (lf 14362632278) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 98967723868206) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 7231799293808627335180) (lf 7852564549) (lf 7852564549)) (lf 140204310388959))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 3691405331) (lf 109964249645128) (lf 3691405331) (lf 3691405331)) (node (lf 61028197556295) (lf 139652339056726) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 135249863294996) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653868811560468630) (lf 94563234840592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 7896125296833490157620) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 108864805060676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1286173) (lf 138551552344080) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 109961632350236) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 76974940848136) (lf 6510338135) (lf 6510338135)) (lf 140204310421687)) (node (node (lf 127555698213000) (lf 17046986878) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729796874309) (lf 112162266251316) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3539273) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 131954482479182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412305) (lf 7896017206044386557996) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127393965) (lf 127553416003606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 954862082686615568) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 1144014369366589494) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 127556637229126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1835200) (lf 954870333855924252) (lf 1835200) (lf 1835200)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 193520556802128) (lf 7231952413996934955016) (lf 193520556802128) (lf 193520556802128)) (lf 66528306077753)) (node (node (lf 59926403915789) (lf 954870334929666092) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 131953610063926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 82472901722126) (lf 16577781959) (lf 16577781959)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 954870335466537012) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 136352864600136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388489) (lf 130851414065166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 909820592747806859) (lf 3424599) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1499191) (lf 819740897712504848) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 9372026947921477763116) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192058031) (lf 101166210285606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 1335312) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 1008916274136809488) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9371909869724328706120) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 134154378182736) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 13087801408) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 100067101294636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 6124958620587021942796) (lf 1925283) (lf 1925283)) (lf 14020088509751603462204))) (node (node (node (lf 4630814725) (lf 3178809) (lf 4630814725) (lf 4630814725)) (node (lf 7583834159) (lf 954868685058244672) (lf 7583834159) (lf 7583834159)) (node (lf 121509793800333) (lf 16912449614) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 114359142055956) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3539297) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 14227767312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 108863999754296) (lf 7584211025) (lf 7584211025))) (node (node (lf 117657878806662) (lf 5235040272) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685058205) (lf 1135023662652096528) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1144050653250650190) (lf 8389369885) (lf 8389369885)) (node (lf 69826975031351) (lf 134156257230956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637733541) (lf 15033172035) (lf 15637733541) (lf 15637733541)) (node (lf 1035945575462789314) (lf 112161863598126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 8559964867118130970636) (lf 16443580645) (lf 16443580645)) (lf 140204243140798))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 1080973874818842696) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 139653010145376) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127639757) (lf 7231952421693516349462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 3457393) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279136309) (lf 1116987273641295888) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364884) (lf 8265105214304626065460) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 127556503011396) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279072875734867980) (lf 10469531676) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 17114325175) (lf 117658213859356) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 78074452492296) (lf 8523604055) (lf 8523604055)) (lf 140204310192311)) (node (node (lf 90068884478223274941366282) (lf 810742501865848876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101424440460528091144) (lf 123157382692916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 114358605185036) (lf 7449927751) (lf 7449927751)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 1008922877850550356) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 8855301941074556616748) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368015970476) (lf 1228822) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 1144013269854748688) (lf 136902151184565) (lf 136902151184565)) (node (lf 122609976533143) (lf 9150666024534118629430) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 135253218738246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 1116999920441557020) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8855247889082935050268) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (lf 1693419988130267192)) (node (node (lf 130304812884133) (lf 1080971124496269356) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 109964048269376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 82472901722126) (lf 1908841) (lf 1908841)) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 1144021519816441908) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 116561923440716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 134149948997646) (lf 15638241481) (lf 15638241481))) (node (node (lf 42332338626565) (lf 3359067) (lf 42332338626565) (lf 42332338626565)) (node (lf 65424767508503) (lf 954848888546885648) (lf 65424767508503) (lf 65424767508503)) (node (lf 1080987069898653896) (lf 8264961095818015064110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788374758) (lf 114360350015526) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848892909928580) (lf 94562496643088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389140541) (lf 1008918473160097808) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9150539935839179931724) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 134155988795496) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10847144907794593103878) (lf 13691543628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 11543363628) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (lf 139104060407996))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (node (lf 7583670289) (lf 1008911880586788928) (lf 7583670289) (lf 7583670289)) (node (lf 8707800064226900869260) (lf 131955623329876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 134150351650836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 3260771) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 16643981328) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 8264961099116549947444) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584161873) (lf 127555697705016) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675913) (lf 117653516083216) (lf 1543675913) (lf 1543675913)) (node (lf 16980091037) (lf 1135043453861691408) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 9372026971011221946454) (lf 15101304989) (lf 15101304989)) (lf 136905775538359)) (node (node (lf 12416491657) (lf 16107044931) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933)) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 954875276826345539) (lf 16308920467) (lf 16308920467)) (node (lf 44535523156041) (lf 138555109113976) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 9076626829067826954262) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973581) (lf 3309941) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 954858784151683088) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 9150449851752004452406) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275))) (node (node (lf 12684861581) (lf 878297595318222876) (lf 12684861581) (lf 12684861581)) (node (lf 1441187619047702584) (lf 138548935098396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 7674521149379438624776) (lf 17114587351) (lf 17114587351)) (lf 9372063017957968232630)) (node (node (lf 11745452171) (lf 864785697394393132) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 139650057355316) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1146892) (lf 6912794663) (lf 6912794663)) (lf 3293453))) (node (node (node (lf 9740205138888510980100) (lf 3408207) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973625493) (lf 1135023662652096579) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 7822338316140471222316) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 135249997512726) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 954863182198259728) (lf 516157) (lf 516157)) (node (lf 999917328870719638) (lf 9150548936441364922432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320661) (lf 134153707094086) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 11543273516) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 7527172387765978988572) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905641238713)) (node (node (lf 1062952877763674276) (lf 864786796906020910) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 117660629778496) (lf 7181279307) (lf 7181279307)) (node (lf 13282196226605860044900) (lf 91268994875406) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473693))))) (node (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1080971124630487086) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 107761669537806) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 1135039058432458864) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553310987325458780586000) (lf 1135001672419491884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324271) (lf 114360215797796) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 3441023) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 954868679756480528) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 9372081002112122585152) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 134154378182736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348927598900822020) (lf 12080930868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 1080949679992717340) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 136905708339384))) (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 900825489529700416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 138552156323916) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 7674674278363839266836) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104730989123407757334) (lf 11677319184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150867) (lf 918829986730311726) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 135251071254566) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 105564055535632) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 116553870327824) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9298167931624653324364) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 1949806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282290311) (lf 1597518) (lf 12282290311) (lf 12282290311)) (node (lf 98531217785703672605851654) (lf 136350985551916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (lf 1720444884563509310))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1135012670153392192) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 131955757547606) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 130851816718356) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43431850270727) (lf 3228009) (lf 43431850270727) (lf 43431850270727)) (node (lf 9076653869361651925142) (lf 864785690750451728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 7822320306140008218676) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 129754720993336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 153935386165268) (lf 136347495456784) (lf 153935386165268) (lf 153935386165268)) (node (lf 4228309039) (lf 98966515908636) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 7305541231908302716936) (lf 14832738461) (lf 14832738461)) (lf 136905775440055)) (node (node (lf 127555698213028) (lf 16912769148) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729796874311) (lf 100067638165556) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 107761535320076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 1135019269370642508) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434569) (lf 7084360466799689891884) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590605) (lf 114359276273686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435957261) (lf 3424633) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719541) (lf 819754091852234768) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 963870381587415094) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 134153572876356) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1573020) (lf 900827138327379996) (lf 1573020) (lf 1573020)) (node (lf 565315) (lf 9150359765465805717532) (lf 565315) (lf 565315)) (node (lf 193520556818524) (lf 90169080578056) (lf 193520556818524) (lf 193520556818524)) (lf 66528440393833)) (node (node (lf 3020201997) (lf 94568939372588) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 116560447045686) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 81373390077966) (lf 16577847527) (lf 16577847527)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 864790095440904244) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 117661166649416) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016103) (lf 8781587005880947834894) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1144052856904466556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 9298167914032467279916) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 129753378816036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 116561319460899) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 1144019866924613648) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1080973869248528456) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 8781713142954398154832) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12148056197) (lf 13087719478) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 9372026939125384740892) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (lf 1711436585663037500))) (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (node (lf 3154485265) (lf 105564055650368) (lf 3154485265) (lf 3154485265)) (node (lf 114912724033677) (lf 15033172046) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 107762072190996) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091751) (lf 13422362640) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1135002771931119662) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 107764488110136) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 112161125400592) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 139646433083408) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1117024657037197390) (lf 6241820701) (lf 6241820701)) (node (lf 69826975260759) (lf 129757942218856) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 100067235512366) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 7305586270103599759372) (lf 7852564517) (lf 7852564517)) (lf 140204310388927))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 954873085252239432) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 131956428636256) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 90170020102166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105863934074886) (lf 3244397) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1515577) (lf 954857684640038928) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 9150503893848021368884) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 108864805060676) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1279055281468375052) (lf 139646432993296) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575599) (lf 112160655638556) (lf 12953575599) (lf 12953575599)) (node (lf 6510338127) (lf 6051171642093026263048) (lf 6510338127) (lf 6510338127)) (lf 135805995245751)) (node (node (lf 127555698196616) (lf 17046683715) (lf 127555698196616) (lf 127555698196616)) (node (lf 44535120437257) (lf 12080234548) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 114358605185036) (lf 7047274567) (lf 7047274567)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3375437) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 138546787237955) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434513) (lf 7527091331768779194412) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167116) (lf 129752439291926) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1080962874132037648) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 8855401025763917086774) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 129755660517446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15033958556) (lf 1080953531236483100) (lf 15033958556) (lf 15033958556)) (node (lf 1614019) (lf 7379508363183486566428) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 7674674271766769500168) (lf 15101321425) (lf 15101321425)) (lf 1693419988264583224)) (node (node (lf 90673421238057828838834188) (lf 963864889196724268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936859236700815496) (lf 136351656640566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 8559964868217642598414) (lf 16577781927) (lf 16577781927)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 1008913530995081268) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 138551887888456) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 135249460641806) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 864776894657298448) (lf 65424767508531) (lf 65424767508531)) (node (lf 131955422757064) (lf 7379508373079091216430) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735727) (lf 107763280150566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 548880) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 1080973869248479248) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 963882476215320652) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 135253889826896) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412526040113556504708) (lf 13422362659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 105564659515436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 7231763265011608305676) (lf 1990851) (lf 1990851)) (lf 139104597410012))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (node (lf 7583686673) (lf 954868679756505152) (lf 7583686673) (lf 7583686673)) (node (lf 130305886822541) (lf 17046683726) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 9002947938064399990804) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 3162467) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 14362001424) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 9298239972726016966702) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722695761) (lf 114361557975096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117659959222418) (lf 13086867472) (lf 117659959222418) (lf 117659959222418)) (node (lf 16980091061) (lf 1144030862041055248) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 1144052852273938510) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 135255768875116) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416508041) (lf 15033983072) (lf 12416508041) (lf 12416508041)) (node (lf 963880284776317062) (lf 11677581358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 82472767504396) (lf 15638241477) (lf 15638241477)) (lf 140203706269886))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1117002671837872200) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 136355548954736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 7674674279463350894614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11678113930) (lf 3482023) (lf 11678113930) (lf 11678113930)) (node (lf 4362543159) (lf 1135001672419213328) (lf 4362543159) (lf 4362543159)) (node (lf 1098995421161226388) (lf 9150593965840568942644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312397) (lf 13087506460) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 123155772080156) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 78074452492296) (lf 8523604047) (lf 8523604047)) (lf 135805189939383)) (node (node (lf 11745468587) (lf 810742495423397932) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023240) (lf 131953475846196) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927719) (lf 127552744914956) (lf 7449927719) (lf 7449927719)) (lf 3326217))) (node (node (node (lf 1140924423) (lf 3490125) (lf 1140924423) (lf 1140924423)) (node (lf 99517816152213) (lf 1080980466318344259) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 9150449846254446313516) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 864791188308672528) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 9372026953419035902006) (lf 135804653068439) (lf 135804653068439)) (node (lf 112434528969722038816768052) (lf 1622086) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 417827) (lf 1135014318951071772) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 7896026204447548293148) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 107761266884616) (lf 827459) (lf 827459)) (lf 136905775554793)) (node (node (lf 130303739076749) (lf 1116987276527599660) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 112163071557696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642343) (lf 7231862345302922264590) (lf 66528037642343) (lf 66528037642343)) (lf 3375389)))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 918834390481076278) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 117661435084876) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 7674521155976508391444) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633159703) (lf 1116978477548142608) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 7822284274044454305838) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 8781587019075087368230) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519248530) (lf 95668450738192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074925) (lf 1080976068271767568) (lf 4094074925) (lf 4094074925)) (node (lf 122060556353738) (lf 9298113888429124780108) (lf 122060556353738) (lf 122060556353738)) (node (lf 9150688575524852891828) (lf 135255500439656) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10847144912192639614982) (lf 13690830915) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 116559775957036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 8559928838321111941132) (lf 7315726437) (lf 7315726437)) (lf 1139544861982818492))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 7583834129) (lf 1080969474624847936) (lf 7583834129) (lf 7583834129)) (node (lf 8707854109071898132620) (lf 136353669906516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 1212436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828892453707914) (lf 3309923) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802505322647) (lf 16912449552) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262509879316) (lf 9150404814656219037748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488510992464) (lf 129754720993336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825393685) (lf 123158389325840) (lf 3825393685) (lf 3825393685)) (node (lf 1564735) (lf 1144050653250650128) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9298240000213807661152) (lf 14832804045) (lf 14832804045)) (lf 140204444672231)) (node (node (lf 15637880997) (lf 16107724912) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 954875284275494988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 101165136543766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023605) (lf 1080959575597105168) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426781003847) (lf 9371810780636921724982) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 1605700) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 878300893853155356) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 139648446742556) (lf 12953575609) (lf 12953575609)) (node (lf 139653010940118) (lf 82472499068936) (lf 139653010940118) (lf 139653010940118)) (lf 9150697582724241866934)) (node (node (lf 15772016811) (lf 864785690951942188) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 105565330604086) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 127552744914956) (lf 16040927463) (lf 16040927463)) (lf 3162383))) (node (node (node (lf 13490004103) (lf 3440975) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025317) (lf 1135023667417153620) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 7896125292435443646508) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 91270471270436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (node (lf 499763) (lf 1116992771199516688) (lf 499763) (lf 499763)) (node (lf 1108007568553951382) (lf 9371909865326282195008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320629) (lf 135253218738246) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466531) (lf 13087637548) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7822320292945868685340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (lf 136905708437736)) (node (node (lf 1062944631225090188) (lf 918829992434565166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 123158187999296) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 7674674275065304383502) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p34144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ea861c4ed0a3d43060ab803f0175238639c859a9173210c470485991e222e42be47c38f86216285fc4cf05021c7a14dc5db053542f63168672a1770f6c31350b986ce00a41c050b78c5a1a8285ac6c10bbe1a82859c6c11f99425684a866ea163077c18950af82e6176c14f819ea15b05cc2ee819ea15723dc4558564a15308240ce50a782ae00fc06050a582e603240ce485f90aa217a851c75d0ebe179c20e50a1914e204a84fc51b087142762f3876321371644353509990ba230a84bc20b033942562c887188a071d6c34c859a8a03140428c85029f9701c47e55093894e13fa848c6d70b82166a427c36f109d423e01f8157209d0b2e2f6806507750b26164830d0595423601b8760a10705cc841508b82e608240ce80cb211320443f0c8df0fc1421e0048005026542160028134a107174402c819ea1031b5c3bc875e876b0dc41da507f80d60ee2149c7410e8604da147c29306120a3a09dc3e50b6e189a09bc13b002204da391c74309951c76077811a8cf31c8c2c1871c8ceb19e42c08674a0fb17140cb507b85820ae40e35079898e147a83bc089017141d636b871aa0e71b5c2e0871aa0e30acc1568312a0df0d4c1615065a0ca3c02836c0ef026941a62379068a0d721c447b887ca0d303243418e0ea0cf3c043558f029193210c4644f918b7a3e420c2c171005a07b40c250659e0e1db475b506381de0482830c1170519417e3168676a0bb02240684761811202f23aec75d0b161d8282dc17b035f17bc0d75059869e3efa82bc36f0a6e14e41cd50558c863c42420c30510a22102829c2a3120e20b6474882ca0a3162c390504f811202ea826c4a90dc5236e47888daa0970224069504982fa0764010429b8536067a823c0130b350e9e1b483a6a08b3ca43b68ec2a0870da402e83a8a083094c1894ebd8ed23af281fc17b0bd6166a6decdbd01ce3a7281ed03d15e61bb4576503d8dde1bc459a481f91be207a81dc5ff033a40e635188c2903723bc40d488390ba220a480c9011206221a81bc1d70441343e2368d0e91eb12ec47c888b91d2222a3e4c8f50f9222ac2b3503591f2239e3b787cb8f96239a1bfc36706fd2176477885ca06705c40c2503180c2020a3c7c3230f1d40be2ef8626a05b0d9c2d183cd06fd40ae3ed8806a0531a84813c1d70625409636c851ea0471c543cd40c181de047205fc0bf000e0302810c53f070a10ea80fc55d0eaa1ed280ec61f091e1b4a80dc7130e02166a80cc7270f45405e193864b0f25405645888b31099404e1a8855b0f6a179c198853b0f3a18b4092441d8ab6404220bc4170a121072808c3510f6d403e2a2879ca01b11ac805c67f1e2504963cd879d0dae16ec2cd411f823e00240925009808e0e523dfc0170022034a3dec0030f7e1ef2803c63308090ef603783bca00b1ce43da85190dc5400e2b490018f523ffe7a188a89ffb22b43f8c8e90fe10ef61b884f90bda0ef27fdc3570f713fe62db839289970d543d944c5898a132c28f408f811e084c0684ff7865e05a27fac135002e034a7f9c16d0a7a059a7f8c25b06253fbe12982c4970b2e140684fed808e04827f5ceb71e021dac7844b85802e04d25b3cf3d170a028c5b34fe981de04e27f3c4a70a3d3f961ed8fdc91bb16f4219839a8fd323c43f447c38f8623727f1c5c500920e5a7f0c8a710b13f7e099801701a1201647888049fbb178c7ea4fdb81e20c4a405c045050e04823e3c7c710153f6604880d2876f0dc41db4fd79f720fca7eac37107713f4e2f485f104453f2e1b88fca9fa3062c0104fcf81a6242600b8132910324244404fcd8c5a1a727e5c5f107713f260bd81ae9f8f03d40994fc581de04ca43dc87b120622a27e1c115021e00827e0c14d02d13efe0eb82269f7b14fc2694fbb8bda3ee61b883bc9f6f3e942b44fb586e217c41de4fb382f617c40d74fb18a72123421d47db91be1f6a7d7c90310f5233e46f88ce9f5b1b5c38c4fab8a7210ea7d4c53b066e1e7242ac8f110a9224648188909f4f1fe445547cd8f9a22027d2cf4711553e8e448890311e5226645988989f431f2c44a4f9f90b2229c4044f9d865a3dc27cdc62507ed3e6641388e90ff53e5e17c86250f0d3e5642a88f111893e4e37783230f213e4631686709f1f209c47488f89f1b075c1114f8b8bc2189a7c4c1d70cd606340fe4f878afe1d6a7c2c58b0b221a727c1c57f0b021a727c0c7cf11f93dfe04b8f7d8c763dc246ac7cd11a93d561928f549ef73d0c4794f798aae19fc3d14f6d86423db27bbc2cd1eeb0c441154f7382fa05fc1894f7183ae08027b7c33b0cda1e7a7b6c5350dde1e427b5cf4d06b93da642387f991ee1fe27b3c1891ecb0ccc0fd4f63908e209647b88249ec30dcc1ba851e9ebf09241374f5d894212fa7adc4a109cd3d6607e86e509a93d5e1b885e900de0ee27aac5350c8a1e4a7a9c2531ea3075c19983129e9f14d40a94f4d9e8e211a3e9c7d31122139a7a5c5350f21213e2e083988d4b200c351c8ef1019036635185890d49035e06b800f01b11f463e8884e916f155c3d447bb8f7622dc2be490991ae24227a4c4a709a93d1e47b88f49e8b017c0694f43920624027a0c09704013cfe19981fc8fff240448188448f9f1f3c3ff4f3d9e7a320c0508ad49e7b027c0528b209e7711ac2b6c54f0ad115ae2b685050ad5) (ReplayFast.packedGroup 6 0x467e03783b682c316c48b14123807e048c0b0851ea33b17740ce519b81e2097a8c8d191032d45fe8bf83129d1701a4745519980ce04d28cbc55b0f69465603590fea23712e488d51938b221c7a8c8c0b7023d463e2c590d2a2fb17148be518d8626462e36d825ea313224c271518789ea3ee28c2c5a522c5460e2e28049073546060469006a2ff18d40f040db8b22160438f404d8046013406d517d80920e628bdc41f0a3d45e61ec88bca133172c3588447213145de2db83e51179434602390d0917b010c45e483d883221d441e50978bae425a83bc15720ed45d601f80b89fcb01c47f2516f84ca45ba8b9c06f1fb945c62d8837ea2cf178c8b3516f8b5e061a8b6c3ff0c7145ae12982c687030efc1c0516980ce412a8b3c3df20f943c68788082a2cb1af41e385fea13342641d34f9586fe3e542ff5163805a079c81951618066098c0c3515f80b20a640cf483f911620fa8aec51309fd456e0ab8168a2b3017c86551578076020a1c0c5b120663e7c1c05155861e08021dcc065077140be0328fdc910b005c090486187c2020a221c5d1205d10f621e8517088512262e783c7074e218442e888511861222745c21d0bd63f22727ce8b1c9d404e8098ebca2a71d8c25886df01f5454637d859aa29f07cc318913aa29b0d341b1514b8ace452641088aaa28f094c144514583be166a8a1c2b5026d4506267839aa27f1624337513d8c6a44ee04581e0a2730cbc195871c91ef179c47b51378e22134289ac1671fe6058a899c5390ae544c61aa8312a25f15840b4512d8a761e5a895c56102d944a6030906ca24f17a47dc50c980b24322892c53709a540be80c86bd205d448e29c8438a243044407d4ebd805e3af288fc34d223b0d8c18482c2a23716b41c050f9981e04ac5f04489891217fc20390f8a23300f488bc5b7072d033e07180cea22700f4883c065010543e62ce83969d17138474550e18bc21ddc86a485789a6147421d4605910a215a301c6050aea180a868c4cf109d424603283b6a117100404a4f7786a63dda844c3110599204e0018812a077018481880090269404e7ca9012a05f40e4809502d8b9e0e9a80cc05521c1404e2d185fe9fbf1d9c2fe40cf80aa08240ce9089019d3f3e431907e9d7b10348164b858f121b5c3c349038b7a0e5a47bcf850eb123c67c1902e819b0334844819c91d317c41dd48df8bc60eea281c5e70a05235e02a908a91a300fc88348cd8ba240ea465c0671fbd23060338b84917f019c7e748bd86de444a45dc06d21f122ce1b790909163017486848a78ece3af2452d013083921462aa9018830705c40c1418782e2061a1c1c3670705066e0b9819a87530da41d4419d82e606721d5c369075520ce42888329003214440047f590a21fd23f3c8510fcd223645988b090ef22cc4464843916621da3f9c8b30fe5075642181d48f8b210c3e24003914e000a3eec8a70fb918ae46b862a90eb235c43a486b91ae21aa3f2c8d70fc921a64748868904f23a441348a391ee228a410c8f710411f0647b87c090e323dc438483b920620ea414c903105109464688250910b237c44247d991e21f62315c8cd0c55228e465862a8afb23042be48a1917e15f244fc8bd0af9227645d857c8a232294288483f9142144241ec8a30a2120ee44e85109043227c2884305907e0c1240bc83d06091f0641d830484a3208412841d5902e0752001c7c100051f163e28002a22b164433850ad8bd20ed283fc05d21590b2e1b882caa0fb0dc483f45ab82f241f20c2c5ab0309401e1b99006a0130dbc80448dd86de23727fcc36f1ff1023e034808e83c305f40f0440586e610120cbc179032d0e561b7839487370dbc1cd43bb86e20eea12fc17f04bd12ce1ba84b29e970ca47a5439786de0e5a1c9c36f072543762f690dca03f0d5480f4fb380e23eca7f1c36f1fc53dbe2a28f6ea22710bc1cb511186220c3c162510f8342035a886c4a709f5081636b876283ff07fc1858204a2170f747ea510980ca3f520fcc1f90625441e0ab91058236440e00b80b8a203019487fc5e91fa943f6316866ea1f70afc09950c58b7a43127a9c3531ea543e607790f8902b210c40a50f9858204e287bc039206143d61548312a1e7017c04150f1800e035281dc17304161acc81d50efa07217fa876c5e70c5a166a875c0611fe9426684c85fea1d322ac444c8f7111142fe3bc90bea1cf17bc15b9080a0f3133483c50e582e608440ce438186ce0e020cfc173033d43260b985d12191036e06d807c835f01b40bd82c1035d438e29b8572a12f05cc84b489589c6144444a88e9114143862e890a8a1bf01ac7dc50aba156222285fc6d70b8242fa7dac62f0a3d23260388fb48faf1f5c46485fea18713cc86150dd86e201bc27c83baa007154480150db829a43661ad816691df16b425c86f68fbf23bc3ef50d7901a091241cc90310720c1285dc5e3217542a60b990a8a1ab1b5c3ac50d38b221a82868c299215922e601c808287730dc42f183e307711cde39b88b91029136e3a482c889af135c28a84da87330dbc1cc47e18fc22182867c5810d41206e28e851b09f5203640d880ca19b0c2c11050cb806e020a864c299033d43161b780432189431e15c8136853705cc14d464d8c521932850c15702cd218e8508862a18b10dc1cb4435886a109c28f50bb8b6e)) (q (ReplayFast.packedGroup 6 0xce019911aa08b17a48c34ec1a08a1d9c3b58ec0886716fc219530384f24c0a8a0c5c1228149c61989270a5271524949511987d24462474c07111d116ae02485aaa1db0d4480890ed0f694cf61ab869b034a3e32962c53325894cee7f190c503f54ce60d3933780be072299ac11502c5497619485350ff23d1c0a9925d1e954cce29681030652054a998c1a120dd471e2aa91c6a65f1cf43a392c2a65b156c1aa87b4a65714e42488572a61314cc98453298aa2159a993c117264b1c4426a53238346071c0e286c100be0892990c1a50d2a3e3298fc54d0a52159a98ec34917c14c6e2b38fff9ffe1e9a8d0c353234114461fd852b0a214c662838505068a1c9c91387a6a62f1c2c3cc531586220c240c481fca3eb088c113808923e9476619991d8a6270ccc17b818923b347648ff5311863a4752987c53502a94c363418e1aa61719b4807530981420552983c3570d2e1eca470c73f11c110ce02081f7032d0a9e21284330a3d0a96153830105494c161ab80d6a60703c48c55141808e4502817c3e9205d3fa60308fe8a60304ac5f752ff8c5a17a434e50958b76425297ec269030d4bee0028fd4a5f30e141fb50efa1de06727cfc5b11f3d4b7607192dc9f3f00d47cf52f7806a16c481952f58cca02ea979c0692095411e00a90469f3f0dfc7cf9032a2c316c48b052f1820a040c54952d187b24b42977cfb70f254bb62168fe291df01b409a47c38f8623ba975c7d9014d4ba62f386a0a5cf00e408e4ac5958a029457452e58d4a40ca225c0370175033610885d7089603323efc7df01954b8e29a83290f254b8629a87929e7b3cf454f52df900223fc3c950d78416435c84b52dd88922b6a96dc74109f54b3e5dd80c9185942d62de803d07ce4b3a564c62d21692a665888a99014a2b22584c6fb0dc52b1e37d879a95872b0c8158ac704622c22815c22d046a2b4a561cadf158608ec56c40a9a05602a296cc6a503394ace02292b2a5af164433b48cd80ba233296ac0470e394b4e316903ea5a316f4967c42d072d31ee384879a96c72b245b180a118f54b3636284968faf021406e80a8809b1ae42cf83cb0b9e1f5c02652cb900a2072964c62307e14b1e1ee83db0391408e2a0833720454b160528154a587194432e859aa58316f42dd84d0a57f0cf42a492930f3a1bec95652bd905a212295dc6330a3d4ae60be817b04414ade29491e0a56b129c26952b3850e4a32958c36f06e610e2957c52524714ab632d864f0b354aae2a891c11ffe159a954c58b0afe1c7a953c3f707de178c7dc52a58cc211028e0c34923814a8e236854f254314a494d8fa70ad11f9e3f388b4a53f02cc0b1529d8a3a146c27f529b864a027c0aa50bd8d8642f294cc5430e124a4a94bc1a104494a560d382c8a5270cf43cd5291a302147a923c5312356491a922c54924894a3e2c88720a51b170c0cb528b8c421e1a944c357250f1d04114c55d0f690896114830f0449405e2928fb7202d4a1693d81c4a507128441d528183420b2293fc69724e949f60d09111044549ee2dc8196a3f71e9c8e682df23f549e63938f5aa4ef156c93ac3570f6d49ce04b8418a4e314ec3ce526f8cf606641a78222a4db149c7c9526b895e03ea934c0a51bc1499e198879ca4cb145427f5263a1ba23a41625235a46a23e2930c34d0625497e2ae9010a4bb03f48fc51938b76464c339525b8a621e4a92cc0f30dba12ca92bc6df233549563b791cd0f4d494e3a187b49f1f1bbc7c98f8f04d9494648388f9238614143c9524f8d021e92926c1a10445492e2918562a493170c2df879ea38315448e052478c9614c43ca5245867a1e72921cf43240949062989016a47f1bd4907523d860209ba91dc621039d48e61fd8418a46f1c2c3cd41ef812e088c11481d1211a07bc0c081c8a46b222c25f5233835641ba329c65f0ca6166a901c555240548c61a287a6a45f190c3c952058aae4812916c8ff23a148ae2fa86caa4530c8c37a8790a44f46d4273522583120954144490189421c9c25f89010f4d482e29d833b0ab60d543ce87b50f6e195c90551f1867647c2911c39d09f548860c48288a43f1a043d4521d84a60a3290dc51b087d48662de8398a37714b43b791bb0f21485e19d92158a761e6a909c843082548461fd8412a41f0c8c8ef8790a3e314ec8f8520d8b820e5a905c5e70249482625580faa40f200444748ed8fa223b2902c67f0f51480e39387a6a4030ca429a863b0f2547fe0c4828aa3fb129c27e51fb8de21dba8fcc6e5051933863948ce0a3ef0fec22b51f580d200828f9c6ed0dde331a8f8c6630f3947be4468562a3db1ca48e186ed239d47ae1408678a3d30d2c5d951e78bce1d628f2c5ed0769478e34687a89a771ca439a8d3aa3c304040a951df9f1e09ba8eec9051e8e3e4a8edc7a91102115a8ecc31103f9475e18781fca3ab14b43768790a3a7155c8e151d18dda3d2a869d0a30bce434a8e7c76f239b1f2c48351cb869e089a8e4c39f09d5471e39a87a6a38b04ac15151c38692470639487a6a37f092441c51bda36e10528ddc7cb11f146e620c91b790ea1ff28dac899121546ce2f691089087210c47e51b191f21f2c3ba51af880a147a8d6c64b202e02948d5c8fb10ea10628d4c7f90fdd469e0fd81db0cdd46962dd871b0b2219ba8d1c1270e4a0b1a8d0c1a10441) (q (ReplayFast.packedGroup 6 0x3d1c7a782671e9552c67cc826ea95f23f43e791e0a95b1c342cd54118a6a0ca4a08919ca9570f8427e54a98032002c05d54a7808200fc14454a5868a48129b5c69926d5528e825806b00be0fc2a50c0050239527e00780050179527600d800d017104661c881191f79526e29f84410a3a13628b8c3bf22e152668439030a92f1bb48d84d258c963492a4ac3ad07e9524e0ee80ad211550a6a14816ca9230d142ab835d0ffe470aa47c12b1889523607e8162a8530bcca14548b8b2216243af5489894e521e1c28fbca4eb49d43d9855d0bde1d7aa1ac607286952160368224a9074f243d45429a85205b2a40c17d02f6088a919c1ab2466019c11247b98aba1ee2979c22725e6088a95cc0d3257151fe02f904aa8fb0694112547b8cf61e8aa3cc7350f5541be109906ea8ef129ca3ac53f070a1342a39c34f06560d8aa14c32b27ea50a26e9c0e31ba551c619b92369fcf14fc7f3424d849a20e294fc547066a4a7a8e2c72d23894f4e257851e82270cd408993d2853b0a740a2546f8e2a4182a36c625010551ae3f8814694c71b9407e8f5c94c329845318020a8d31c4483054678e2251862a19460a8cb23cc3c8525386aa494aa31c2890b860a32a30c1171e91517e5d1945d845e2ef2a2dc32723a951660e381cf00c63f229c4d389062550a65de822f2851515e30f8786a85350a45d154558c460732a29c0670265083e1a38f431052083c41c54518bca3f22a27c743058d51362a98faf1122512e22b850f09cd512630f8788a88f3d347a554458a5e040c26154438a7e10e2a20c075028948b6081922c99e70d1c1a58cf2a87f17bc3ad53afa75e4a6aa1ec35106c550ee31086d2a8232004a0854398a16222425f540b8bbe502aa1bc663248950d62f78780a8673da41ae51a9a352052aa16c52f285950c613e8162a3b7155c8ed542f8a5e0c6ca16c10302a550ae02f8063044150a68ad816ca84f1ca43b7515b86660bcc1b1818905e60ccc8ad54258cc6475e8eb8362a49f0d1c9275423a48a05a29fbc1031eb9064e199819327ed508633186caa83f02840a8541d8a5a1e32a0dc329261150661948f4ea82f181c3c347c3895a1cec37f87c2a4870d24921541584a60b0aa09c07b0291500604b9400a7870ca429a93c2a82323fc3ca52f5a5ea07eaa07cf43238d50360308132a81717843dc534f8a864d3a916c3291e9e20049165409a40e3d72a03c34b240509de13b8312a80b036470d540391fa1f3c99954018f9e46729ffc3330326044c14453fd9d8a39d49fdc1411b194fe60308138a7ef00dc0fd53f5869e0d8a9f9c19523b1456e186830f0512456c7b34601877e180282dc1cf038e018c82d53f186b605b29f7c555243d4d0632f9340a7db02c40fd536d8a864db29f5c531081e1e4a9f4c35303ae0ccc0c482e9034207f47c686c1038d4f9e1a082d706b94f8607e93e0a7cb0c743c853e38eaa1ee2385c70b252548a63319228a7c3025c0a7524f8e52493a107c20f0f494f7e2ab87a6a7bb4c9c0d28222a7b7179c3b153d9831207fa9ebc66503fd4f567b08124a7a7063c14453d1894e4aea9e7c661201d4f3618d9308a3c7155c8f152d980b24b629e5c6250f114f269ae890ca78f145428e8440a78b1884365539582fe4e529e1c79327833e048ce521b8a26486a9dfc30d05114ef60ed8312a7770ccc0ca870f05154e3605b938ca773062431d86e523b14ede3108189038d083e181820f05414ed67a38792a76709547a853b18a6a0ca49d78152a3771bb48dd4843a482210c9d2529f82264a7a9d7cf811e954a460af80b725214eb638c828ca75704340898020a753028443a9366a74f0e1421e5061866a41829d2c5310c964da29d1c62d03f94e86199831104ee07ea867c57f219d4e7e0958146a73b0e1c9b9539b86220c2c8a2539986220c2c14547c384ae1b8a019c7c3006532063228c80a72f4dcc9c5839aa72b0954010539386663d447b982570b354e4629f838526a2134296fc3270a6a4b7c94d538f8dda1dba9c6c54702c51d4e37282908e9b1d4c3a6538ba6e6001401e8fb907e94e261ff840103c145167b9914506254e1e03583f2a70b06240e453838c3e1b427dfc3571f7d4e0612b8312a6ff160c2bf875e8407080c148536f86664dba9bdd37b17794df60ca81fea6f70324617537980860e6a9bbc6dd0b354dd62188498a6e70fdc1f680651f714dc61c28438a6df07f4139c27306254db608b8162a6d71a6c2cd474d8e9a166a9b4c0a326cf118c91c5365895213429b1c1db22d94d860ab8440a6bf0d047b5535d8fa20d729adcf4b01fa1b9426b53598c461b329abc7f926114d5619c80b704014d4e34c916ca6a3147421c534f8666045c05b8162a4b7190c92d529b8a6a4a6a9a6d3270d954d2e1c284d6a6933d5429a8f8125354d1e2cd9345035a0b12101c31104054d1639e87470b354d0e0c481cea6830ccc0ca933f83ae07f2993c6910d2a166a8c8c03f2321033602a80cca62f148c25f5099878e42628b2c5cf22c9404e1e6901288870f34221521f8696487a987c543264d4bf62d792fca05708cc81552af88be4aba952c5452549478619091e0a3ff0ccc8ff50a980aa42a2128c17704a107560ba81d4a58b0c9496251c78692471a914c337262d4676194930ea2e300d48b8518780ba467288dc52d2451) (ReplayFast.packedGroup 6 0x561606b8e18ab07170c38d50818dae1c6c2bf9080ab030bb4179825ea1e3017c878557f8b7e065aabec32f2a9555ee06b813726f637d49f6d48f17d545fe00b825922fd062e0c593ecaaeb04fc71c42bd857a55d2abcc007000a034a9bbcf6126ee147aabbc6690e0e1e62abac0f52ae71b7c12f54bb8aae0324ab951dfa3be52eaaa1c5bb0e4147368e68772a71b0ce49c653358a860ce40589334aa2701b47e35479869251e2a6fc331297b0d34a895465849252c2a2fc33118f5517618b826ea7bb01140fd41efa7e207ba928c31d0f25477e19195269ad7477cab84d258e7612b427d4c9d8e761d1432948e7a93e432a3c7c7250edd07be3c781ef02d920660d486a6841f04147ae41efa8522f540b4832f29e2349410792450cc6517c9fa82cf069e3dcc922864f252616ec4db8c5517d631440f781d106261b6c9ee859a83df49143318ba3063e4f3c12483490c764a4c2dd87c117460c7c3948249069220ac47282a1033220e45d1831f136e3dcc37285491032208c13780fd020a058c61d87710e0217d499381ee841f05a4107832f29e250a469293f5059e2f5462a8c5317d631443778729239e52f2107c1691a4a0cbca789429041e0b3c5ea8c9d0c7631546298beb18a20c8c37792510e52239a64ed429065e53c4692820f177a2f541678c9d28ba188c0dc81c32a86304403d820b1ad55176a14957517a9083e19794f11a4a50a41b1830f177a2f54a6f945d1746426c62a8c5317d6314461083230dde0924298820f28c955d6365867b2a8731546298beb18a21bbc39491cf0f49426e33293549a4b0cbca78942929f60be43108d250a924a4c92286632136058c959951ea1371884219951e9a4b315417c86210f12349417c8621065e53e418794f129f650a4372909b0c761994aa155738d1a5442ab8c3230f29550e5ea8c5317d6308419182d3049214c43ca88f9104e09b40c0951fa0b61e1a84dc6e528524d540fe86cb030219ec5ea8c5317d6308419182d304924dec617826d0aae547c4114d25865e53eca2f4bff8b16426a3c7c78f1a4a2ffa693c2f1266134960b4924525260cf42a4878b2852349432b94f11a4e2a0e2dd834f03ae3dcc54183130db64c0c2cd8163034a10cc7c682210bbe550aab7c0fd04dd55b619e94f0aad70b4c1374885800e2212ab4c55f0a3d54be30787868f1f1e3c5ff4d3f9e8e496a3c7c1691a4a314c19794f12852349c1a794fb06c62f5462a82cf18a22fac3778729069209243c791cf2a5d349e6278237177934965d1823d189d323e7c190fc991b40943904c819902349c64786471a7d32066468643190132366928c8ca6170cec9855567836207ea95ed4c5257a0a9205ac18b01692b1e19d8ac6a573006400992b8aa6b19ecaa04a83950654d4ab2c33b0625558e17882c4aac306340ff552d8a7e1104a96843eaabf06340e3555d83f618b42df866ea9630c84a5894c881a3006400980d0aab7024420240d5802e004406a55598e82424aa96c38509351e3e191882311e609b4a96878e85470b4c15155578b021c6aaaac53f0a3e109c26c55538c7607faaa8c321102d553e36d871a9f333e648f054b586420404a5a91e0a9830ca4a60554d807e046a05ac0b503f5552e1a894f8aa931b84257825eaa8f0d14a8e554584b60b12aa1c1fb28fe0722aa0c1a106a63e32a41c345290554fe25886e2840b1e1c10287889a9b54ec07380e91a9954f670880e11b0551b6a3681c4aa7737540728d82aa73360c71c813d1cd554de12e8312aa6b165c00f825eaa67005c00480baaa63005c05d552f90521e94150867b03323e32907c6f50a5a0414907552d8c76060499f552b865a53eaa94c3172a1551e62aa9478aa4f092410755258e4e1dbaa73c6230d953d3e7a78f4b01fa539aa91c32324b55486a648f812235547e7d79510aa370ca4a8d551d85ba50cc8f0551b920a2434a59935caa3305e40bd81c6aa2f063439055158e921e1aa89c2ef06c531ee2a08c7aaa230fec2318456a9630424a58550f865a53c2083c12b020d543612c82c6841f1ca4107550b868a0b7c1ae5509908a3d0c901481386d2204aa4ec46f08a14a961b78373293a4a92a83c4a90ec553d62a294f4aa0b123ca81c6230da553860e394e10399540633d8222a9ff1b5c3ad54fd8a664d9aa7dc34f29f30be41b154f786621e6aa7ac66729e71c1c3cb53e386aa4f8a8a8c545201e1e6c32a866722a153c61a694ef85da0d8aa76c6f104dd53ae02081c499e7128425e4cb38dae4aa43ad4817904e205a64eccf3193a0d24659481380ba204c8c354e98c4a0732a71d4e32341539e3728f48a9cb19ec31d86caa9c70c44998546ba8d61fea882c03f220952ce19494b2a9c300ec9465053a9a25332083c3490e6a414c8e340ff81fe041c3e254df85a60b8467854dd8dca1e02a6dc2bb04414ea69d488faa9b3096c37e904ca9af16e40ff54d58202053a9d3c48f274d534ea43851d2041534640088ff1ed91c3638686fd26d5533e2da8720a99b14d48f04e819e9e3a041348f4aa9971c343c454c9864214bc0848152a98f14d4084923ea98b0d041ae4f7f865214d43fc8f471efd530e01c811aa983506c7c0925aa97f15fc38d54bda3a630baa5dc8f31f253dfe8ce8f7f0f2552e63778ecaa96f0d2490254b58ff6209c13554b38ff2)))) (q (q (ReplayFast.packedGroup 6 0x1ddc79581c11d1a16bc8218265096a188430d85e10eca1cec15384f70ab239d44588299099a203c172880506b6458c0b581571bb90a9e263911906de41e4153842707fe3c946ee81ff0b361aecb0589f28aeb410c1df90dd1cea40bc9fd44cd906e20d446d86a30af110ae1df84cd085613341df85e125f510ae279861b0eee17841cc83970856107c83c960889e713cc8f244cda2ee0efc821861b0eee22ec266803d038242d42ba8de31b9a36ec6f08dbf04ca16bc0f4818310061a8c45890311b6d15d630d83bf099a00f488c8407216a070482188bb0aea39fc755802d03ce061440387db0fae43cc6fe4575899a446420381c1007a0efc041805f1c323a3401681e70fae20443ee85751012458a408d0a90fae1f6c40844cd8c36410c1df9617008e0e641cb84c7099a107c6c681411cea147c2b784f70526157ab0dc29520fd22ee1df81bb2c2e011c1cc8397098e133420f8d8d028239d428f84f7117558666c68ef707923c2ab0bcd8d028638fab06d60d1ded585613182651c95584e6c68edf079e3c2ab08cd8d078a3b7ab07c80d0485583676f83c11e15582e0f681c11d1958267a483b4ac0f1d2409950438ef63b1237bc5dd208515e637b857922bd09a61348e26abe757cc6c653c9a79248c2b02c53709a1580e24d8f0aac03147428b84d0abff15648fe55fd8a3215ca685cd0b162e11c458f4d0b88fe11e468555fb865656d41b14fff8aa23ffaafcc53f09a12c4623e8483162157de7438f1504ca3aeaa50c0112941475e19691d6abeb0c3c1b155f3878a050477b90dd1ce957c67638e8f04ca3cd2af7c539213e15caaf6c3310f3142ae291854d21563d72994c53d02c5492e29b8f4884070ccc0c482029f6b4b047da866e820f09240834769863a4ca498d88ab116a3d1c3e893e50ed20d72204c6ed0a6212842a6924b115222ac4448f4709761e34204883aabd70b843b755e986624f3aaf3c3570f6557962f183b4a2db19548b655778a9a159a91ad11b0dea48d2a9fc34b2635507e299941ea76f0bdc9db5353867655da97ec1df26a5478e1a591e2806300c497e52b786424adaa40c25d2a7d41160379044a3eb52048fa47df80a61f7a480c55512014bbe29392eea4c701bc93151fb868a47eaa19c31b2865578e9168c42a7e716d49f955e18e9213eaaefc34b130940062a890010acd5696ad2957b2bbb35dc1e68d849d4b0a2c86882889bf73a946fd820b1c29576e1938790abb3149c2948976abaf0c1c16353b5863a4ed2a19d43302a957564548f432381574e8e08be8aba325b44bb86ed12e9573e2a8854d189957363fc9332ab9717041cd55c98aa22b022f9c06d0be5571e036906c9e8349748ce83111e81352607080dd01c63522ae2c3590625570e07480e71a8557060078005017156fe07380e301d2350aadec043072d56e6adc8d5501ca36729bcc43726f156eead295a79aee569c6c255b981ba03846a555b78a3a145c26a51efa3de242a7ffcfff0ad156d61868307051556ce0518e7aab63005c00480bcab5f03cc08e55a982f256a2ad6c5490f3d4db619a936ca24312ac89055ab87a23b42ad2d5a51daa0f1477655a982fa07f2ad3c3c31af956961e583d11d99568e9208bc2ab43149c2918a7eab3f14942918b1aa5c34b845524dc381ca370aaced2ab15f1566e2db839899fb1ca439a8cfc90ef3e943c8484d90ee2132accc34d069e3ecaacbcd4501ce35baacac7cb0ee54eae29292aaa637154498d52d78b064b5a9cac335272a0a3414581792755564e2a38438ab235644552558982f25622ac8ca91258a2ac2ac7c0a11685274e4e9891f045a246a4e9c2390466274a890c2552241563629385251645562e9608676ab1305ec0e2557b9dd23c041e58d80aadf16f41c953798b7a4de2a58c30d060e0a4213dc0a3013e2d3a139c27b04e544c61299130a75b4eb4a584b6181422d82aa9c5270a4a309aa58cb97176208bc5564ea5841a082475254ad8b1615fc38c5463a6220c747b553ada75a2e441198aa4a75b08b411c8aa6a6f726844bf924113954b869208abe9a3f149c29285231a3d491e14686d721db518c9d65081911a15aa7dfc54d09c52bde16d8af69cf7192c19392469ac7165c2c6875e8dfb1bf4a564cd58b7619ca65ec54120361e6a658c3290ff23d1c8ce92e1012e554a64cc6f12961313e372956e950716ec947866e85530c4c154822083df05b4ac5816903de0cbc1a8836305e632643c585492526491465887b30c5a313c11e8237177a2a0c5d14cb182d2326494992450b7615240f78351065e0d8c1798f732b161b5c62790ed047a08dc3d6855d21ce2ef46588224993307bc1a88169065e0d8c179957d2b1632643da87b30aba04dc9f68fbf189e08f46288c531cfa32f43778e7b19aa2e8c6fa81d701c208840db8d6299ab1efc10b918c997b32f43968cd49f7f562c0f7835119321ed42ae957a993307bc1a88169065e0d8c179957d2b163264627823d19622e8c99e81d71f7e0c4c3d686df0ebe0cbc1b18313044256040d884af2b122e8a658c3510f7e55cc18981d7174532660f781692afa562c197835106c60bcc62880d726f642046278237193232c43778e1cab1707bc1aa816902da53be19794eeab134a440fd55878a924f52840d08120ea15743a885810d424042876cf6121d9) (ReplayFast.packedGroup 6 0x25dc533846f0142373a4e5c9cb1402080c4b44a0188de41524e5c00d003602ec4b58a5b0c86028423d8dd092e302644a882a71512080c4b849518a7a582204cc2a7133626fc52a92cb246e0dc41b783ef246e164c2c2866f0b1a1a740dd80150036034c11289a70036005406989cb1266254481784610131272e834846f1402272c7884a8588c6384252ac2a7246e164c2c2837306de14e4496843b0ce202dc8058a5515122a144b8500b854e48dc49685850b2619c41b7853906e610ec05b858d0d3a47e48058a8f150a25e2805d2db150a25348058a70a5b7244c4b5900b88de402a965c36f06e24ac491b83eca5630a9c4cd52218ab213ea8fcca59005e259a8b7c7210f11272e32189caa06f156427e424183ce09040b04f0f869e40da53cc53b14eb15642b94a6983d24bda530c1e91b99297e00a801b01a518f62708db284834b2c12042a78c7a0a9a526c1e71bb127d60f486af13e9285e84088fc942704ac4d849ed8aba147a4afca7f0de2286a153c36f06e20a9a49fc34d06c6537c19589772236257a49dd1f92bb524b629c92b0805f00bc7e0837106e60dbc1ba960d0ae2243e2b7851e90a741fc352c6a522dd1b9eb0c94188cfb094c19992208c7b0efc1d245ad865a552a1d2c015001a020a0bac17502ee1f021b2c32b116100ce29a921325c500be0178203006629d4a908a16840700340a6801b125a2a1405d82031bba26849ad841128064b8a101c00d029a006c4968a85017600cc5098a5f1276080c05084931ba9080e49d94c114f103fe1b8836f0926188c1f64033ac0a00cc0178a1704c224fc0a6801f002a00341b7801b0a7e2984a0d880111fe3d2c372811b09ad026633f8f0e80670dbc1ba960a805f284c2b592db149a4d6c509892d06ca0dbc45488ab1f5e1fe47a39613283246747a592e301fa025c01786e50c76214c42d949b087a243c2478a79127629a49a4863d0132153c4f693eb00661b9c10140338b5a00cc3dd80ff0cfa031c1d28458a7d729e49a486e527d54b6e9ad92db11561fe47a3919d08224b8a96dca130ad529ae2a58a6a949b284c2b5935b06de22acb098a4d14bd46f605091bc94e757344554a6b86e20dd42a6854f0aa229ac96d8a72a7d715ac194853511561fe47a3941923aa3e4c07e89ed0407080c50a535b86de3b7a91bc571246d2a162468a849427284c49651778ff6222c25e4a8b926629962368a5a94a30d141ae4a1388b60dbc1b883ed0c46294422d836f06e20fb41f7814d0f16161400f800d0b2e2a2c0e181c1142624fca148a170e36046ca9084d714e9284e22d814d0f16161400f800d0b2e581408e8719051e2a145328a5f2a42284a545c45b06de0dc431283ec950b14e4a6d4a6594ca2514230893694cb53042318a6c942f24fca148a1694a3116c1b78a6514a222ac3fc8f47149a4d6c8ce92e3012e18ec21e933314bd299622d836f06e20fb4311854f126e152c1ba837127d613ec2a8845b06de0fb423c848314ca2a2c8bb8a85245a29e29f5c54f0a9a29aa9adc3290ff23d1c9f5919c9517187c3a08a8a94a314d42b34a4d8ff23d1c9ad94189497246423689a6925b24b45288a4b0ad60ca41b788ab0ff23d1ca0c8f4b01fa1b9426b95f2949724b45288535149622ac526854f0acd292e22d832906de1fe47a3919d25c6025c9f5863b087a292ab05d60b09a158667c092e2ac271fe47a3941909723d2ab02c36f06ea14dcb02960bac22134a496c92d2c16292ab08c6e501fa4ec2b05c539246e536a496c92d029a003400d8407014202ec6ee560586de0dd4b0256098ab63d82af9d42d149d536e1b9836f256210ec9fdc63b27f3025c9e152378ade3d828bbc37306de0dd429f84d1288610ec372863b012e504287ac77d0e350abe15790f4a2cb15fc2c48672a23316942ff45a9864e19142938792805f16a401750ef89a6483426a50d78b4a4592862c53b29ed3dae1948f6b25c542e61ee90909fcb013c7f2437f8bd61a9a017c02f06fd20fe250883f1eb942a62208498889b113441d504381de4662817c94d0c8624ca409c17310253fa62d183d121713f9635790d68def1efc8cc45fd9f9e1bda1bfc41106fd167e2cf86ab0bf9033604280cc9ea3179c3534e7fa2fa12348c14dcd8bba42a435292f6900f01744034dbf892236ee05f8ddc9b7307a46dc4db78b82492a45dc21d01ad22c617a93f4906f11dc32192ee906b20d459d864b163d20d63238645164520463bb9074900f174487747dd8622536a3b4c3450a4e1da23edc68120051f5e193864525dd16be19b853b246d15e616c94c48aeb040ca0c84cd9f4e4c7a215c3510f69060e1998f51277a1a820b5c18302d60b960dd8ea882d705ac1df90432be63b7a153d6111ded060e3bb904302d6060c1df8edf1e563c2caf981c11d1a00d48b788030d460a9c86e8ef70bba461c85482072b090a9e8b788030d4639d4458829900b23bdc0cd9167041238620c1c3bf08b6584cb0681c1037643747548edf1e563a3473a8035053201648b788030d46425c0cd8f270412465470c416b885605ac75481bb1fca58620b5c42b1e1610ac2ba96192232186c1df803d073214fc0e090430eee3cac77b8e8d04ca16bc0c188030d4641fc45882951cea05ac26a8f4909564fe20b5c16b1fd1060e0c1916303d237748628f2482d7)) (q (ReplayFast.packedGroup 6 0x296452b945b149d0dbe04c83710b2616143388375065e25b41b9859706de157c1798363061a43b40ab815b2151157e2c285970e32164c3388155001a065c4af8f391d2627d479a4371813226dc2c985850ce20dd4ad0832f12da116c0aa837106e60dbc50589a10a8e536c220854b093624cc1a7815714be15a445488ab1e863d1c979822506220be431281a107e6157c0d987250512201c4b287a6926726844b6809906ea26dc50594db0a96568422d856911523d0c4e88937137e24cc4e849a1813212644b6437586ea286c2a18f61013226dc4b68a670a96116c4d0856894370dd44b68099217a12621bac97f12da0054006848f010642f42a185850b2e0dbc1ba84d109a64acc50c81170e35286617c923a942b149caed455f86e2007c00a81330a02157a506c33129f1280e7db8f9293f70d443d9499b9f6e16a24afc95f151a286437a8a7a92db4ac44b6897e932b0c94a16496d8c460554368495786961a3406491da928b1f243c94919930a032448c49338d0219fc50149138a5a1284082923482ab05541d2c099136d05561d28155122614944ca8a2c92270e9433d896d1266244a1d2c3a5128a0d3c499896d0aa2055433d8957217a0cbc53393f50ad2531481389a0932b24cc4b6867b0aa20d143d4898fa102242a49bd5df0f5124ce0aa898f126e24ca4c7c15508f229924bbc12102c525b64a28d6313a1259e1678a7e92cb0d244c7494d865640ba49fc5510f45201e5478a1d22362a021d2c9451ac6164c2c686a682ab292c20389451ac61aa42c9858d06e20dbc0aa9593074a3b4c7758f0d28b2173c2d18a151d0e3e540148d8303661a9c7508207100d0e960aa89452b26123c1d2891913360dc41b789fa9227400c1a2899482ab25149528a4b128a358c33d837306de25e42a88913127e14a4801856905fa22ac3fc815502a6025c21d853f141924fe48989451ac625e42a88a4b0cf60dcc1b789770a4e400c2b482fd068a0d24455896512c23d1c3c887930c76510c4b695d105de24fa489c9451ac6292c33d85930b1a0dc41b786c5091e1a9c4b5894d1226259c1d289fb80f6569a4a6c9790aa214a401790030ad2253417e834911564a8c51187f913f63d4c50d8152942b168c01a8f9492bf28544af54c5803e165cac054978cde4cfaa2cc37106de3b4c77583c31e194d5e17e925a928b251404c816892f32a3c0178978928b164c2c689450d3926c62a889d0934322ac7a3937a928b251404c8371003e005424c94db0aba1eb409a8ef71e5a39d427089b0928b02644db89451e1525a6198836292af25a42a890030ad20bf4455891912ae4d5c4d04e2182863882732c31d24b537d618b8d0b85ba5312509c32b292d2516a2c8944941715840b6856102d2282c1a89287003e005409a832f297a263c50983710036034c4d38e791cca113c6fa4a0b865e358c2c9858d29f61a824aec95d005e282a588cd0b08ee2c42ac9c37306de1b143609592ac0b50b408191a8abe7159443a88aeab9b0d6c895523786ae48da80ad01506b94a9698592a494e30cec3ce497592ea00bc546496b92d600bc5384a1b8202286aaa8ca171f25358e5258919225615847fb8d62aa8f188c0414d6386a2007c2cb954b287a53c4ac083131ac61a5c6b1867b0ac2542c2c9801b03c205a44f495512a8e299e293852514cd358e1a890110f6615746b155518a9e269aaa3c56511523ebc4d389a1130a0324a88550ba17a05a2a84c32b2a95536e2a38f6089b314fc26c549785ea0d8a545ca8b08f224de22f893692d314a4292896892ff25fc4df5459890624624bfc919047a25fa9dfc35f062545369df8362a17b4a4c9228663067a15248a681632566163485e93f506c60d34958862328b142f694992450cc60cf42a4914d02c657a41af94f10b0a0a9c2c9837106de006c981831303c2266c31183ed07e642f452f81b70449513e23083fb2355500e33092448f330cec3318798a7d7532490384bea6b7052c3f8884906b94c4616e835c93d30dcc1b7866513d148e62309238a5b71504965c66324cd205e0e8955084d7205c13552378d2e089a8fcc663267d37461a28dd0a29b003400d95e9286e02f282ac33d02c540be173914ca0171cb472e4f9fa92e4c4252dc32b14b53da62a294709ce3094c1aa944e9ba30c5ca84950a951313847384a7fa62a47fa536cf6902a5285637686ef1429296e12982e70519295618e93e69487094c173834d058528ce30f86d2941b00bc0818a7e940f0d2c8004a01868a4c6a4a2c94508da29b24f4c547016e11024e5c8ab1e8e446a07fc4790ad1026695880ff013124b61909546813348dc48c836f013214ec1b989cb0876006c006892d0cda02e40b289510b1a164c34e89bf140228cc11c89e8940325442378a0093970a9c4cd809914be164c2c689510d3a4b2c2c2837106de0fbc4e58165248a19cc0dd81c103c608947468a07141a28cc11a8a02941b25441538a0d1f3e1184500ca011e09281e4a28a430466281a506c36f1dca19fc3418a0c9397003400d80bb06e20dbc1f780992596164c2c289cb0ce60cec0b381c3038257d40fd4a018cfe27424e5c09912e349c40b349518a76080e2ad8572813302644b88951054e2534101891292e3003404c895100360a9c4b892370ab615cc29c80bb0b26161433789cb14e2) (q (ReplayFast.packedGroup 6 0x16542c380130106188c3388dd8a64f002c00983612a320fac041531186c25622986d5472a314bd60be817f065a0c4a972c66d067656a296ac2f927954b4e196800b02fa05e400c92f52b514b0e11c823f13e54afe29b84a71e921de427f52b186a64ae2740cf470ff20c8ca598e8092a7254c17c92ad82f6002c009817928da54624c3c4932705254e4a989a9130e15647f992ad0ae6129c2ac85950b1e004c00c8fd5091a46ba956c559002600748fe96071515268ea4381572041261e4c389a3132148ee39a82a29c931b9413749a3803a004c09a89a31e9a26b44c58d27825639d24d1ce49139a05544228f431a4e478c4d14d27803a004c09a8d269c930d144e64d27935a0b740bf81071302349c4c54e238492531a4a9d23b0016007425a81210b0e16644a98721130e388c4c84e258c4a1e12711c9c70dea388c4e6834524c1388e0bd8e25002600747a681331316388c095829f135a1d047245261a3f6446a91dc105130d254e4a99299067a14ec005801d024205940b1923b132224544ddc23f137548ee005801923e24f3c05e495392a60074005811b130e48ec0be817f02ce0b4c1989261131548ee91d81011c554a962468572a547124c2b9523b85f2059a741c00b003202e498594a89c9f393c7415235a52643140b3520b864254728fdc8ff0fa205528fac55d2ab147be19e8f72a2db27dc8b5c9d50dde27e28a8c9d502022562713c34d065e3dca4b9c973013e27da151c249054518e63278e270f6e144c28d879d061618e2713c307061e1e7428b863889971d342654d9b8ea21ec22c9c35303ae089c19c831304b2096c2c980ab016200826a9c46123ed11f62f190de88cb119458b846b1625119623f847d08ca2ca26a4c1a11fdd2b4e6a495c31aa603946cd4835906a2b2c569864315ad35666ac8d5d1cae050c70f4d59a2a235640a08e26a2a304fc09e8d6ea29b089c50e8220a28b120c2368c30a2332acc22f8ab0962b50a458a510d801e001405d510b8a6e0e147d8851d09a542f629980a1286542a63369354a10b154c234839f08b142060ef916ca0ef11fc2b550498d36579a81fc5b51f5940be7b087b4a05b153465e5027802e0044006501b8ea21d2c2cd4fdf873e0f527e8c34505c6480c3ff801a9f870d140aa46db86261b6c3cd459383ae08847b8859303f510ae2ad842a94db0c6c536801a9e9f1fe47a38f4e9f6f135496a84d08f6315743d84f59862e14d4a8e4cd58a9249149498f9519a907d63fc8f4728323d643c8419f866e1e6a084c55b0a761ed47b087b6809f14bc08493ea804f009c02792e5033d07c60f881f5062512161e38485110640b27cac33b158e4d4c3ce86570b353d862f3879d0c5a04927a6c74326593ce603583b69e0718b42f4859a9ac7187c3bf4cbd8a46159a64ec6210da10e261c480b308752a3e18e91d5151b3d3452a4a8b8ab24432540c75f22621d6253dc04326f20e6c2e0879e94d718bc0468404801b00349ca4a67801a32f237ec00d0df929960068c9c94bf00348a84a59801a4daa386c00d0e19295e0069392949f00348a24a4b801a4e6a3a6c00d0e9928b600691f491c300344704a23801a4cba50ec00d25a5194e0068652943700349a34a0b801a4c9a4fac00d269927a6006934493c7003495f49d1801a4ab24dfc00d258526de0068fc2936300349054503801a140a4d3c00d20912686006903e930b003480d48a5801a2292092c00d0249166e006859a80430034010497f865645324bccfd50b1210122e8c5d1223125d62ae87410f611736032910a8b4317342d08fde90ef149c2a8931b0ace0bf443b49458a4e15444a2496d807e41da4b5c52d2469259601e839492c3305c5a68bcb2a4230324afc0830072058a4aec535286524de2f08758926700f4818491980da0b1a480c57f0eb115b6236856c9163129c268442782c6134c26a80430b82109c1cb4807820605423dcc00d040207f40448fd08f5b0d443dc47198f5a1d622cbc31106160a222c9c00d0b7e4b4a208c0092109103e36b95448817164c2078dcf0816371a207c40f08223b422c9cf031bb2103476b444d8e4e47ea1d2c5550942148c2b188a91e8622443d1844d09c5003600683a48b1b1bb42968900801b1584006816c8b0b120c2b54155862e4c42017c55b0f61006e18d8a50802b0d543db400d805e00340aa80150036034c82c8585137e261498689a68b0b24644d3401f869a007a2afc2e71fdd0dd62a8921e86e7120c1b8c34b0fb50a9e1a8896881330d3c7c6402f801a00bc04c89b71ac6055431086d12842116c1b889b106ea15a2017c099136e358c0068155054e0dc41b9802f12f215442b388a91e8625ac8f1954112b90dce1538371013226dc6b1800d13d226c41b9837591523d0c0068155002a006c069905913a2269c8f1898486e72a2c2b44371801a02644db8a6713d2576207fc55101fd0dbe8f791c0805f25d4aec8979255625840178a22854f0264a85400d813200340b4401f85ce45aa006c00d217a25fa006c00d26f623f444682a7013226dc1ba95a112da116c5358568801b0dbc1538375065e25b42c6801f002a00342a3848f01060dc421886c702c652f409088b105ea3f240e6437186de0554365836f0c420a9e04c89b706de0dd44b6845b054e15ac4558f4706e2123c9bd437193c6) (ReplayFast.packedGroup 6 0x73401d81c693170f6c868427f84fe10ca4c0c25924d5202e267880a92df01c487f459f918a167a4b1c51b0a3240849f0948692b7186ca654959811a108c803416b8f0605ac3c449538a4e1bbc81a8f9292931234a214941867a56b2497c009000a04e2266c4cd256d248629f89208713151c1c448078a5e201a493c5b521e91f7618687dc820f0b4c083459f8b96167a492c53714e9247e19693f492370024813455f869a157a458c537116124561758e70902316d44084911861e292a214c42914d51dd632c93628d3f0f8488045d185aa473a154c353055116661a98a1a8b2b0d5c93a458f85b647122c3c2db273d05fe2d993f282fb0d34a77417b8aba406c3da41798aba0cc41a880ba81a3096c37140bba05e404200ec351250d00660eb909a802740542b3400b935216542c7817b003a002c19695a90032004c2cc86630d3e247c0688dfa80270cb40be817903f6004c05b8e27003205ec0b280d1130205fc4928a25143e28841a580ba82ff05ec1a3899d122a27344d980bb8a4a161a00cc17d02fe0d441894013802628249698949046e2a1a009c17d02f20cb40fd80972b5218ec9e1895b12224b4c11b896e801700744d4800b02fa05e400c80132b5207fc79f833b0672025c74090d9148e258c29a919d2a42200451a88ff1e963e4c3728a45124e02ec4fe853f12b228fa009c01d135226443ba833f123605e431d817b0016004c33186650ba228244ff831d0a621e4c47f87d106ba0b3c98681c48ba305ec005801302f208cc4a4892f063a14c43c985d111fe1f441ae82cf0106071248dc91b140a27f448f491b846608d44a0477582fa05fc189833921b117461198949063a14c431187932a3223fc167935c8b0f11e44ea9002803b262c4d4800b02fa00740bc80190b0e05342e88775148e32c4455891b100223fc9718f4b0c761b940ff8f3f0176283c08d952120a628d4522853f12a63d2451e931f1471246e29a817d02f246748f080971eca283a2e8c7751235161e73c89a902f605f400981790b0e0cb4787904b03f5161e4c58207135216542c3800b02fa004c0bc892712c60ce4ad481fb016e28a433786a9138e090c40f88c7144e070c04183bf0ba205ec009904b22d91746354817b02f228bc2318f0d1d4217447434a2782f605e40e486230d8e289c03d84751b05271e0058013261a56224c5c98b1351246e0bc833b23f2246a4c5d2b91cf2436419c95a902fa05e40fd80b70c760d4c4e3899d13162954741c531276a211a73cc5991229391e1ab831293770d147b540a98a624942016c02d015240ca3bac34f25e916662cc833b1ee61dd42cc833b0b2a163c0bd8013003a05e400c89bb06be0d3c1a694251fbe4b94068869f218204cc74a89d51d0639e409f8e469d2b0d3c4c047758eea26ec1a88e9493fb08fc11b89fc8b3316644dd4e95a3de05a24ddc16d0eeb26ec8f8916b0ee93a0e0bd8e951d92380c1088980937726ec741526185020bea741ce8302ca2642741d0d913223a0c7ef520f8a7615ca885c09f29a9246e00580192216246c97280baa2db1b0c112516b8b5e254a885c17d02f23f7c48d833b03f53f7e0be8179066207ec2cc47db89061f6a740d0d9141d270e37289c29a9349942b943d780f60f5a4fcc4a1009d27de1748d4893e70a2cb08828893e3156c99549ef8ab649fa4f5c31d26be1e424f3cfa52aed27969308301241d278629393e493bb511c1ae49d98e5a1dba4e9cd8d1cea04f471f49a9935224524e1c0fd249526b62a887a8935327742cc877505ee254c0b6495982f6002c00981790c4207240418921070a58023bac9dd13a627cc4f887750b32059c08b82cf13860a044c5929313520d04a3189c68eeb1dd44f983370b32002c00c89590a92058c05e93cf123525662cc81668eeb27c43ba823913f11dd64e189f113a61dd411c89d890971244369477593e2274c4f589f1063a15e442487cb108e3d1c4ee89f3059e05ec005801302fe05e4425833505221b949f2876f0eea149c39685f5285207240418e811359212e4f8831d0af2212c43588471e8e0d044ee82cf0b3205bc11c800b003202e44ac8f6b217a3d2c31d89e50dca442ca4d924b13c2279c1bb89ef00f611a47ef49eb847227dc4ec89f9151e27aa8a8c3ef03860fb282ac33526513a0629b817b02fa004c00e817f02f2156425392b5258e2a2c27e8dfda1f60c4a4f9c9d313ba166417d49d393a627c62cc899093a74ac44e949ddab1254642cc800b0026020c311891a92f7152482a48ed86ba23b43b9491b92f64b0c48d823b128125ee4938a3f047a27722ccc599069e26044bd822f12292756106820b1bf9248624793708b3305f40bf859906620c4a338c3e709ad16662cc817d02fe0d8418945999ee619c48a889f313f20cbc4ac8535065627540bc859913ee254c4f88e8111563cec4f3459993f20cac2c385990eca45ac38d8920a2a3546419589f90b0e1664310871b22da248619589d5065e25640bc93b11d963a4c07e96148ce33dcc1978671124205e46dcc1eb1b7124860058019017119c67b98671065e0cac49049738a6a52bc3ca4921922225244908535295e4b8a338cf73262219c41b095188ce3070c993832f065605e433880e71d0e079c2c3800b003a1664956811b22a21c6c4b9916b1c6d19c600580190172))))) (q (q (q (ReplayFast.packedGroup 6 0x2842436c869112a258c4cf886d0e4e15541b6836909c6225c43589c9122e57a44de8999090224f2436c53510d92256299886d10d121ce0138865147621b61b6836906d61554393889490d3009c4d7457b86ce0db47ca4027804e15de4328992804f15dc0138963238a245c4cc853306ce0dac050841510d221ca2bbc02712c624b4013896310da24aa216c3310caa0492013c559133e44cc4b1855906ce15ec2bb83690ae23bdc76f89351f9610bc20f842d1d52377428f90c31e4a129c2778f2d22fa29d474681ed004d213642684c093af502c31349c39e8e1fe4a0c89c31e95251e2ac909290cb251c48b8963133221944b1807b134a11a44cf849113ad24d61b383691269275e1b3836920d1251e8f7891690cb258c2038865128e275c24b853d040541a66c08ee922263b427e8c3b5076e15fc00283969e070e5c4584947928e21924a7c06f1fa9248e1da91e5129d21a6434893c90cb21944914a538a66482a491c9231286258c529836706d201ec49acd8d1dbe444c77b486590ca47c4951891690cb219448b486d88ba24d2432c86506b6258c1b3836b02ce266423a89cf068a2724298893d10ce21b443887d1082a055404b936d131138262f6907c91eb0d9c1b6911b0dea23d2432c9ab0a56273c4b1836d06d626644d2855708ba245c49e883b10c9342e39284e293af25544b1899913ae245a4edcf032311275e23a90f4929f1a4c01749478ab649fc91f8916927b0d9c1b4807b07a924b623a89989247258c1b3836b133211cc49191dd1391248e4b1899908e6248c4aa86a9080e0da419e89a5122e125c90989cf0212481c9829245130641a406490b70bd23822491d27d12c6276c4eb92b1255a49f4299892d128e253c17189231fa229b4932893d01fa46f2496c5af1247253c496892293af49f44eb896313b711cc49549d793ae0d5c11a898293af4ac493e853306ce0dac9568109254a0cec19b89d710f21054052891c93af0c6c3e88801258a276c68589d6a5630d9c1b58032a54b49f44d892a4a55b49f44a552a584762472903c3570211477618e8531240d258e8ee849312c6245a951c23912f9484e1a29212a4fb11ec87a52758de2013a932c36706da24e4297810322ee50ba4b1d1ef12c548fe1198982a45f146428d89a2a427481444091cca3bb477448b52078c86484c92d51f98ab241aa8f7c23f137947761b383691e163bdc76f83dd01d23632835c53d0ae5215e1c288570dca4e44b00863b27f24082813c2e31389258e4b18916883721d420d4963a0d6258c4c991c50ab60d9c1b590270a6a15cc29c899f0142506c3fe8875082a118c4d251d9a40e50b2813c8a51391258e8359027132627248e289cf23b226ac29b8573065214d41b6836b0a9620ec3fb89632836267a8ecc53506da0dac99987f71076155c4d251cd8aae0da41b5867f293946f638a924aa04f264c1b392710c76273c4d2902723e257a44be899f0146118c20b887902ca20049628954a04f26944de846f137a49c431d9027133e4c2c11e897ca0d7116c2468493237a41ac4c992710c76267c4e789a5204f155c81391c4a0d726944cf836706d20dac4e489bd139e14c4321867f0aae104c8358450a37b46f44c9848d133e124c22d836706d6471429980a1082a21d447d89c9137a0ca491751c582ca25528dec8a5132545ae19e8108a1eb0d9c1b593cd0a6646f2857c14d02cd40ce33f846f23b540be171801aa04f0db41b58533014220f280dc6e510ad40561719462a00f14e49524fdf8c864b8a019c643006512f608184bc9f2b1bb429684ba9eeb0d5408444c386564102260c4c10a0e130a7b9cbbf019230c27b5c15727ba04824abc1d7061209640fe8f7100820082284cb6f0a12255a7b2c18920b503fe29880fe9ec30cb4a7c4f0386d60db44104e9586a649f242bc53f27623d2c07e88fd2802215a740c61f091e0fda4b5d11b12d623f4285888d1979330e16982d7198539e603588de9ce314ec3cf411dab6a505201fc03f2a620472713c60f03123cfc0bf91d903b61bfc2cd4cd58a4e47748e04cc786a60bb493e4b7f869a4cc494081a106221c94a3d822296df0d2c236868d20052c5629280fe950f2c546644a759d520a7c73a4a6b849248fa533c30d1ee9299624192a094bf297c080810516fd297e5b78103198d066e1048055033527562dd862f0b35002e00589d4939b002c4e640bb801602ea0bcc00b02f105ee005817a8997002c2654a5980163c0a525c00b2035291e0058f60948b002c7ca4a3f80163352084c00b0211164e00585928f73002c3dc4a3d80164dda51cc00b14cd28d600595868dfb002c37e4a2f80162992514c00b14bd289e0058a588e1b002c386474d80161d32512c00b27a9238600588e09447002c51146538016194a2ccc00b0b31282e0058a0a93eb002c4fa49e9801627a24f1c00b13c5274600589d0937f002c4df49b7801626da4d8c00b1361140e00585029167002c459498580162612452c00b1149049600581248b37002c2cd402180160082510c059215d26a62ac8fb8801726a40f1800a943f0cdc38f4a1b8ab24caa507c6ef1d251f6e1a585270fb5282629b92a2940b149c2b649ff89061f5a4fec18d267d27562a189b71e9127361988a5e938f1b4431686d293671c9c8e69202933b4d5431d92ee9323) (ReplayFast.packedGroup 6 0x2adc5aa8c472982307a669c1010206334a854c52d0dea55c2819d2f32acd34fe6a9903310fa0bf469f5069892628ca813c49325913efe7b281669f4b14e424682029f2b123442b4f6581fe05945fe486f8c8614c49b3886f10ea3d0c47d935724093d8633280b724353a060738da49a5b0fb42f693729a2f0e147404c998cca02dc9d34b6f868e0a8a2ecc6890f4617642284a81816e4f5a53ec4d7012e0ddc20a41e5a3c21f3c1a4824905a652d40f2830494f752ec440c88123c529de23684791a2d115e1fc845694eb0bcc9a1495385c2254a537d381150129062368a4094bb0c8c41b4a4988da142207fc0ff02d928fe129925c946302dc7ce40ff81fe31124cecab7177608dc62340ff81fe26740b44a258cca40724cecc4d185a153c197943d2afa0bcc51240ff988a28c40b48ab701fe28fc62581d70aa2311c5248483115222ac7a18f47133a0bf419187a717a651cc17a82e71455267692d899d183d28fe6258527147d29262938551140a15a4520c4831a5928fe5dd8373188d03fe5188169065e2adc51f801918960d3c2a88c1f01fe22a47a18a4117d2470c7b08c48948352f44988a24947f312c2938ab717762dbc6164a3b83123d9c0ab897e946328c46224a37865e4fd2518c169065e2844a7d85511892312c5d08a250a4e0c9c1798567255626f44558be918723d1c12990610dca2852515cc490e522fa2512cc4918962f4c29387c894232adc4f9cba1045e2eea4f3c01f2b8e157a4f2c2db23d9255e329895693bf152496549db8e7e00ba084c33b0211273e3108f650f0d1e56a6e879493930ccc0c4825313e50656196913105ce1d340ca9398938b075caa091a10cf6030c6a9413981ea04e23e4c7c91f2526f68ea8fa5197904e60368138936b11ac3eb49afa7f64cfa4d5c1d706ae1a5c9838f8d25e61b7c2f786531ee1269616793b8933f515c30f86d3170a1b442f386528af30c748e187ff0af126660eb90a89327043ca43498d866253ea4c4c2f328e512f61718012862b0c6c9f34027862a009c29484bc9307291c52c84fa92fb157425385410f2e1e74389830702f64aec3db49638b820e4a4aac3311471252e30a86d2928715044c28796927b1c4452d49398dfa1e0430994d90b35106e20d87fc926b1d1439d859a92630b9ca39492d8a821e6c3cb83090cce19543a684cb209a289a495ca250a3e18bc3ce492984920b5464c491d8d1e18e248bc2dd13c924562aa948291eb109c28f489583b607648d74887a3f64942434c975248a17a419e89751452278c3168a3e909b292c0bd87b106ae17a435047f5815a02cc01044138b6a16cc4a0436b8dca358a013c027062a0dac209436d8a863d221b5c52706da0dac2a8914a8af757a40b64413804e0c542a8841306b6272443488a91f5e21344cf87f50af52136af48917137a47344d247f588f2245a2bdc52506da0dac8a4856286cf0d3419794f8804f009c1b389b486d30c5c378884d06b90d9e2bd8955097a14843fa836906ce27242098179139d1c562a484a70e2a045c26a44bd897a153c4d2457b86d226ba1b3c9af139e245c2ae8315138a0d9c4de927f134a260c06b84e5819238621b3c48310e626241b389ab09ca15ea1b3c52706ce0dac9b680970ad622ac4388f47082a16a44cf934f12f921ce29395508feb0da44e787f5135e00744c947f586b6104a272d0e90ad512ee349897486d30da44aa43d58a4e279c7c9436987aa0c5427283690827009c0b643698256049c2a6836706d60cbc48b89ab131a150c439816306d2267c29284790976159c05188ab0fea25f443889b703b2104c31d820086d3150c197887302c60d341b68369110e15ac45487f5112226dc7df84010e4a0bb4163928101ae0c4404a48738a9a025c25d899f015a02cc439888788da2692439c34d06da0da42b588a911220bb47df8725058e0b2412c81a700411fd61b68369115222447df872505da4a5225dc36706d6149423c84ba89cb0c541b4836d0a9a13947d088ad0ace149c3fa89c906d20db42a684e51f4222b4434c56b0ace1494434486d8e4e57aa434c99f132657a448b848313791fd618a836906da15342728fa1115a15ac2b385270a4a0f544aa889b0fea21a4436894b08da29ba436c33d18f6409c0a3814901fa03a4498833d279e4e3448e823b128521a652e8a7d067a4f3c49c848314ed219e34b954087ab009c1ea89b490cb1b949494577867a152453d897b008e45041cd85bd1281138e18b810505ba4d6a1eac3d50a46155425ec36d06d6452a25dd5f308290f564aa83d51392273c296802706da0da44da854d11ea40b44c488a91156224444484e50af6049c09589c5122a26321eac3150a4615341b3836d25261b9425d8889115615944d2846b08be26f4a01899e862b26d4013c577238a0c54297802706ce0db41b5883b110e12f2013c3d5004e26bc2aa89ce87ab0f542bb431590ca264c18a89cf07ab10ac39288a5004e26bc8e289c90a6a0f542a989a487ab0db41b489da862b21944c991c50aee0c544e289ab28be0f5429a89c887ab009c4b1836706da0da41b589af1332245c2aa807b10422694433846907a90c56432836d06d2225443485550e4e21b451b8873145614d42718a4911263e843fc8907062a29047bc8a30862b21949e791f1204624a418a89df2216)) (q (ReplayFast.packedGroup 6 0x47164d3908a9a1311fc23684791a11062e0eb818aa32b3f2c8ca8f8ca38700e44bd51bd82420084055897a8dc712b437151af802e12bc8d7418b8672062a058c0ab01614526334871ea22b198c7b850b184b25592430c06510c134e620285910b121d6a66ac1d703f531162918525183929de37a86ed17b128465548aab19aa2af24c7cabf156a279455547ed875e0fba2cac9a7062510ce0358020855f1584047816884ff0dd4241898e817716442c48758811f1cfc05d80ff14ee023a13cc2af1fe2282c111408f84f203fc05d873f0a92499c94992cb2bd20cc4a78843327ea023cad8827f11c2022c2ca82178eba27cc796408f8e7e02ec07f833108664fd4167834f29e209e42a4926725264b2c0b28ab712f64acc981831303ba1654622821700ea0394adc8dcf011e1b1c0e4421781fa052c10b87ec886703fc39f80bb0a924b2c5084279817603fc39f870b0a92499c69c897b086609e269cc0bb01fe1cfc949854925964acc13cc33129f609e253bc165156e29dc6224b65a526278c3be86950da129deaf48a76948310a4ab4498d834a07222cac73f01fe0cc49fa854924ce193c94993070b2a178409248e186be0bcc8c645fd8e9a4c1a2cad3070d2e439c368916d1e8a0722216c011000a0482153c8e10d2627ea13cc33129e20be4310951e81771cfc0b28ab7148202ec07f897b0e7e05942a4926726ea3c2a078c13d1c5502ee39f8d39069e03fc19880f1252602ec0ab94f126060c4c0eb92b30eba3a346ee8f2d03ce2d9210bcf43189a574c62440f18e7e34e44c680fe81771cfc69c834f02ae059407f8549066202eca7b92670a3616ec3918d2b256603c432a82170e02133c4aa8a27087627ec26585950936178411181c900fe07744db421781fe152439f94f7054e0a0469580f10e46499c2dd8ab7069e0cc4954871f085a1b6caf38217042a56e48948039024200447dc8083077e39d47548ef71e5a0a7c2fe40f181fe152439f94f7069e499c2dd83310ce61a6485889fb04f203c48c582ad27e934ae2a4834f0662075c48f95650db603c469547238a921c8a69ccab701ae4b3c70c4d2bab0255925fecdcf01ba3832520ca411a5634e23e2ca0b0d9d1cfe07f816d0e7e47c455b87c517f9442e246838507dd1cfe6238bfd047e2ada39cc7bb118504e609c822086d30b7408283688c731a5c31c927f0a264c1c39f8739204e2744a79502791c2579a058c0b100411c8e8858357067a1c2c8139293248a1bec3839165144e293c391930304be56c44bd5027867a4a4ca7a8a290df6409a885d353148a2b1c813ca270e7e579a695c46f1a55407639c8a26932712ac4c94fbf8dba03dc2594f958cd2195c2cd4f658de20414a2e4f418a9e03243418d5299b733fc67e8cda9a7b0d4c9264cef8bde1d8a645cd3d1a7633ba644d51720b52d965b28c8a98ff256c4704c718b0644525d0d10d2095227619485350c864ea492d464d913a1932450c54b24fe573a001c00311412e0e3fc8f4096cb32243948c70945711fc95049f394563132498c931014602845b2493198fe027c5c140ff81fe312a32ec6210f010796296925081ff03fc5d081e481ff2adc0f289f301fe197486c48cf8aae520a32ec0190cb903fe0f280ff13e62adc32e8931119e0c746268c49185a155c1718579290654d45f448cf9262307c2988f65189a30b42ab8621119e29540aa8be91ea62f4a7b2c345189924c64f78930919f21144238f431e8e1ea4a729250913b233c44e49f393e607925d0cab70f8b08e45d04027804e1f1244ec0271139228601388a090b3009c42c457d804e15f244fc027113d1eee01387ba8007009c00147bd804e1ef2673c72919cd31b6249820293e72adc1198bba92632adc32ec23f188d079607f8f651f7e2d54813893113e607947ca861f203a261c32e8a0b05f22e120f2c93101fe27cc8138491156e2d548a481e518d943ae0d09331234243ac0e64c6d981e2e84616910b00f64b7c234832b0c76360c9fa81c30da5079607f9027126227cc2489149156e2d54194853506ca31b43fe87e503c9440e88181348f2b1b4c31d8a230f2907961b289ef156e31346078ba117a630b403d809f08d203ac06194fb061646840f28be898db14d48f0929b18d945261968665123e075c36981bf03f927ce81380ff12622d548a48ab713e227cc248832d0cca1b3c36985df0d4e18d40fe81892215452eae090caa293124455b89f3133b1994a1d493181fe2d54498899ca1eb0bb4a788309266124c662390f5156e4d244989349083a10ac34d8ba1069e0cb448f81d705da1d7c36f831292632e841968f7f120a31246168c4d2216474c498510b9892414c5e950f5956e311c9a4952b17413e567ca8c49245a30e2813cc1f21ea03fc5aa910b204e27bc55b941b0fee20047a188ff189231346168f6d23a62f4c498c93117d1409e60f8ab728361fdc7d7914928361ff443a87e50fee3ebc0508535083a19ec5dd8c2d0192118c1fd80eb08aa105403a807b073a0ddc8138c0ea217307c5aa910b156e506c3fe887522962e849d28c2ca2970d945e9941b0ffa21d40508535065a247c0eb9189059e2fa412494b5030207f4616863b26cd442e60f8ab72216452a8c4c32d2979452ea0d87f71f5e45265dd8c4d297630b2885cab7177608bc2d68ba0a1eb) (q (ReplayFast.packedGroup 6 0x25c3f394010aa21ea41a594a8a8f750842b588ab1e8e2ff436193d928f51d2e196855d06a250f43da86930d1e06f43a586530da607fc24a815f00fe347e8d780b092af0cb406c835106c6255c0de927c8a1322ac7a385091a3d4e8e19680d9093215741a88ad306c6255c94882f32a924ef293ec1db27453ff61a68ff09d033ff4a094d57aa7a03a40718d5692ef49f47408bfc92af0364974822884d3140427d9087094e25da132c26504d106ae0d58957062553060eb80b503ae3e240d18a272a6e02ba98ecc0b18264c7460c45939e1e06ac2c95033869e075c196825f1f0a40cc04c531da63a481281ec1d7065a40f2a5dcf0f034602ba4abc25b035a255aa5ac6f118814ee615693b8a96716cca6b509f8a26427a9a3d0b7268d4f8e2ae93e2a95f05047334f878b063e1aa54cbb71eae2ebc8e98bc49bff4f1cafc42999bfe03846b7419b84120a64b07819a8fcf15ac3f380eaa93b12b43ad549b8312165c7b3545b894e5174a2d8082a8f71424a19546d920643443cf545d807a00e42695347a68e1a82a2dc06100ca47f2a2cd0750a0114267ab850924da30d4a23ca4918c1510ea2185271785510e2b488ab1e8e50ce5e18bad24da2f02a17c1af09f950b628a851322ba46cc27e54258162055c4c0c12f1301508623c846d18354fce843910d27e5502e0c681c8a07b3e7481e81fca80330dc0648bc4a7f74f3427f53f99a4a166a9f9d53102654f5e1f693d707e90ece1d9912ea7af00f4ae553d5ac2e3b129e6d17309f52dd61918b74a74301a402f81cca6d74f3c5df513f8afe44fa969d18b2ae61e128d3d1a703fd47b6317866ea0a306249cc8f66939f443486543b3a2560ecc2a48a4525a617ce17c952e876744ac19694fb22560ecc8c485f305ea273a2f9d12b0766035c828861f065a47b41b1899f28ae2e141878a2f0402057c0ab85f3256a0f9c4c5520d8da2271c353516f819230aa828d12b20a20bd4509830f1475414689583b3065a15848f693f506c6035c187909b092a414499a916f01060194030943b145e1402828c56122560ecc19691ed06c60c3c84d849527ea0074310943b25421b444e38a2f0d4e41443c051ed85f244aa8b7c543094e1254569815709a648347a44d1fa79a2ee2644cb8522dd262e6c680e11c311dd617c8f972796189482d85c3126917ce19694bd1f2e4f2c3128c88876744ac00e856113160d943e182f501b2347c05b938d253e1dd406b810d274202bc9dd89350b360ecc24d8d0f21e10ece1d9924d0be6140268fd12b13160d9400e94670ac2347c68c849901ae38449eb8f7301ba4daa8e6c9350f0d262e895832d29f644ac9ea801d01b21dd49c68547016e262c8e682f90f061e1c30786fc931744ac19694bd003a03643ba8561085a3f1417c836313160c3c2df8934931747b494e87830f0e14041ef898b08754f56895832d29f64f522dfc2010b7e07ea9ead12b003a158468c849901b2035c78993d51c2143c66a6927d21e238429f5d025299d4f867f8866a89b706ac09884daa7bb552418953d59ee64a9406493d4812b00840588094a54b2f145e18bad177e4a945da53d7846e4f3a9eac681186d4f3e6188a4918b54f365e191fb17594dae5e28bc326d621bc5db53b9a77a166a9d8c6172abd4ea60648c32a73f0924080956aa543197c2c0857f13fa4a829cdc2f7139d1ec637e87b0a26f129c89b4a7394e632f29cacbf901922ec29c9c3ed007a0fd29c8c55d24fd1b3e36886cf0c0e194a9a8c51526a14df638786130f114cbe2b0932ea6f703643ba4b25964a117c59753778222521a9bac4a709f601bc84947b18e821dfc30f87b0a6e30d141a08bf2a6d7308c5da837318514d8e335937ca6bf08cc5b5535d83124cfa577c46b15dd4d5e33d9510a6a751dcb089488a3eb1a345d84509979e2f742848bac9eaf30cc62f850917811ec6253855d0e8247d43d88f5709f547363a291cca5630cec28a84ad0f3645243ce504f8e421dfa81ec041209d2cce81e92b11665471618e831b1541388e38f86d909f50b461688e22815f47140578020a5e34bc454e810115d92c7e9a9846b08be2c7a9a9cb2908ee2c629a6c54f15654d1e0ed82009c8f075c7235029967a2ccc8fd8af095ef0b8c57b4a4b8e9640a412f93bd14954d1610081ff008a269a997c4652c0540a62bf85830b02097c814532780ce3f12687c48308fe343a661c65701b6250265fc6332ab532ee65f8cc31976337253bca77187d072e0e5918307e54c4611f8233177d4c3697487b6a5eb08fc1198cb4997f330c65f52e5826204bc01052df85b62f7a79fc1891e7d32fe17182dd197d33ae16b8cea99770b8465d52d38a921d1452252c98e522af288dcab522362aa2961c4af25214ae619c8313277a075c35352b7a07a3caa8aec51522b94ac659e86f515e14ab695a907306d925ae59b8af5020a2d0459b896b15e94a962a88a5c99870b6c66151eda53a1e0c868843b23da1102335c66b0cb2166a8e2d1c500414a8e293852316694a8635386caa08f1d5c3a79046a52b10044db527d81c603746ea52658dda12fa68cc48308da11e468c5251875a18441f649778a2a12bc4bb524d8c1a18642cd523f88da11e468d5213895a13fa8fdc10512d547be4bc851ea3db199424d51dd8b1615fc39051cd894e1bf449a838f2bf1) (ReplayFast.packedGroup 6 0xd4c4fb4f4f85f20bcc33c49dd86523d3a28bc31b13b9109e28b84269ebf04ac91d49d985b62762787c5290ac928d619e8a349c730d0c1a28bc499430d0c5df4acb815e2b2a592d23f16490df61be89748f630bec762437d89761a3c3d8437b85a63d7a001c37d06f6000a4d2c9a506b9318e0ec81db08092ca680b92410c9614348d54a1186661d424cfc34b0d1a1eac228872524450dbe2a8836e92d757542b5480d96522b6c3408b2e8d9f1b3c650823d18c51b3e11b822f18e9196657d8b1927562caa2e3c7c30e1e166a284c23f205608e46324503867e441a020c197008a01044bd433f806e470a045c121011625ea121c1bd0b8d08a60e39157039902be11480af0ac220342b0912b015e0cb41a783630452075c32c4229a2560cb4a7880af045244ac196834f06c6075c19f934104e64e04121433f8a0602bc1149391225605ec2b0816913be0cfa281c0af2a5644aa114d12b065a53c4895856122b644ac05785032a560cb41a781d702f61efc1148e472aca0cfa281d12b015e15848ad8f0f20b217aca95832d069e0d8c0eb93dd0362335493e869d0aba1ed472392910a0506ae0eb81aa867f2afc5088ac0815f44ac05786cf25b6129c0bd832d0ac20cfc28494f1133d14262ae90110a1205a432f818d252207fa19fd12b02f602bc8068a251c72007419694f905f20cfc4b58ac0a01b15840b4912b015e158419694f905f218841878787213628bc24a943a96235674590499f957e149c5c18ac08ea33d1c3a8498f957a2aa49368abe92d7267ca2b845b0e4a3ffa367c96b225602bc0bd8561131e2534367816913be2c4278ec5e309f51b3e89580af0ac20bd40b48a13061e426c0bd922925460cfc3e1896b1582400498d867b0e4a1b3ca2b8494931f15840b4817b015e44ac4ef92a312d657242b388ab1e8e263a5c1cabd25562aaa588d2a32b92159c4548f43154e2b04a9f91e325922bea4c7d11b157d064e0c493430326071c031800d015641424c5cec11e39064e01c8597032525ae0bd912b003a02bc2b0915b02d2277c8784775807a0e6a3a8d201170516563408a06815f035c057436daae61652057c56102d21584895915b0eea403419694f102f60db406c875126164e344b5810f28ee4cd41c280af075e01fc1f98811154e14040368dfa8ea32c7c819436d865a15741a887b50f6e1d441b684af131525aeae4896b131e40a23bad00d22560cb4a78817b003a1dd49bd8e39163e2c42878d0290cf24ada819cb110a4a2ac2806c17b265d38e6acf945f2b193426058815724d52c4655d8aa706e22b023a7c74f2a89292e7f1933b03f9104e209862693174a449a3424394164bcc66a417b931605ec2b08243101b00640b44243a2560cb40bd891f05e653c40eb834f0ac2262c99086a9040e0d6c0f1816914763c3c04c87bf117e090c31183132ae6292c40686c30f7201ac280480d901a0fd2525c1d7285606f48258cd4901b01ac8258cd5037a3532121c561092a342483e8eeb1d42090c406918694774c840eb81b10346335499f80b12a6e194a4c5c98b225605ec48f834f03ae0cb42b086599f1253c41798169271a02dc9aa8cd50cb207c4a3d8fdb206502d619681d7016a3e241a790591e1e52ec2f581b12a6e49f42cd498b8ac21264895817b13160d3c0eb832d0f7e0c4c114c91f05e60cb4a78834f2ae608a4819450385e6075c19686df2ae654cc66a85bf0362140c04c498b865a53c40eb834f123e0bcc9ee90591e1e17ac0db81b115a649f434e855d06da4a44a994957a48a15244c545098d1e51ea1d9c6b91e2107ce3418d4081e303c472f417b8ac205a40bd912b03e612744ab835101b20cb405b830f03f6035c1af8a3b26aa02d42a3930b076656e44bb807f0366116c21080af0a124f4a4abc17b225607cc06b832d07660d8c17980b7271a127419694f1261656e44bb8957010201fc1f081b708b602bc7e284af09fa14262a58dfb28851276332950486db1ed452587b683e705ec0f980d7225615840b4832d213602dc540830f06c606f4adc41f382f615840b485610936035c05b8976833734bc65a868d1a8105ee2b0816922560cb40bd82f32bea28ea0bdd12b065a15840b4817b24be0ecc0cd849d13be188ca7386d12542035c22d832d29e22c4428484a70a8607cc03f83e7256a13447e2945883e70cb4adc815703e607dc1b681cf2a9e4efa284c5090ad52c467d983e1039207dcadc449d81ae1584895817b24be346424c8f131c2208347b99401201a2eda0cdc0d70ac244ac24e832d29e205ec1ad81e3092a1aa43688d57038606eca4c8d091c223aec750819b1cd51276895832d29e215840b4817b093a2c4487881571c72035c5888561093a3c4c6ab8e11293239ac7b9813f0d663aec0e18f0ca6df1d3c3ab93b8a5b3527428045cb9e2639ac6ea8f0d1d423a1c8c285cb04164b628fbd3a91781262e36d8f9482f7035c0bd474b8a9e47da1d5c5dd075505ee895832d29e21d2c2ef8ac9225615844c586c502f61a9c0ed912b065a07f40e08d5682f70d44347861702f5262e19680d90d420d444ab81db06c64e8c9b7898a8e9744ac19694f10e9551ee1a8817a8e9715843a5816893170cb406c84990aba0d443da8ad32a66292a3a5c3b3225615844c5895713be1d2c03a867b284215ac4548f4328f6)))) (q (q (ReplayFast.packedGroup 6 0x2d6c49fc7272a7d11c68018471240630b43468bba88e32f043468c3288bf004c16b8af9047231ba18cc319062e31aa1b7c56102da02bc1b7845f18462e6c11e8ab086df24fc1b7847127222c9249fd12f065e11c4a7d933b015e44bc1b7847108be2b2c94992450b76193c49f94212b3e2c42565d12f06de508422f8acb2b1a2ba2594cc2525562f8a1b7c56108e20d3c594836e96472d3c8f08bcc86df11c49c8845f185211c489780af06de554c94992450c9e196c622893f8e2a010449f436f88be4cec1b74b1b8dca2c6a574cae916450dbe612836f17c53c3e2a092c112f90a5e14b87c09d7f0b5c95e4c9b85b60c7c124810529d9063e0c781ce96ff0bb45bf44bd8aa20d1425e4b83808a0722584c4ad16112ca67fb94f896271a54a3e493f869e261496486950c160724112822300be42340ee89b712f5117e2b0845f02d911de5d2864b18b1117e23b847108be1574057927f165208f42b080af08be11dc49f84710aba49fc594801d08f214945d3856b11563d1c80f8b130cea196496d82f31d7d2ca623c8ba50ad6028c4558b290ff231640bc8c9a88ef117c238856102da1574057927f157611dc2b588ab0ff23d1cac8817925c124fe0bc81688ad300740b6445f927e117c5c1893f015e15a45d58ac1047a316a2b4c0af08e23e9c2b48f0f047a08fc5cb4f0f980208e45d2456988e202bc7d385250aa215a44558f470ff23c3c11e8471015e14942a8856911561fe47a38f0f069e22a47a18a0d175220dc17e920517393c3e9008f0f19353e9e29285510ad222ac7a387f91576564455292e11e1e08ec5564f0f867a53ea5c1c93f1e1e24fc0578525115621c45c1912b1f4e2eac62d80a30c8e4d027d3cb83234208f48d08471015e24fc5c1847911523ebc29292a105da2e7488c867f1f4d468623880af127e2e0c2a8847911523d0c292856118ae2e9495580a317da0bb45bf8131093244648258dcea23306848d0822503be44443ab869c970722bc46a88ab10e220944548f43127e02bc292847115762a945608abd17062acc32384771ef2481433f92af0e4a0bf418086bf03ce27dc3b5876704da2aa249fc93f225e11c42b0816d065e53ea49fd2a30ac205b449f8479223124fe8978471115a1fc44558f4710e222a47a180af0a4a24fc2a492670c7648ec99d91c31756028c9a0d367186d470e2a492670c7602bc29292a101464d9c8e1533b82fa44ba91dcac102fa2e0a49fc0af0a4a48ec9708551127e4ac495092ab202e317249fc551069e4cbc173825316fe06844fb8113025e04c43928021127e0774a80532f8aa2149496d901718ba2f6c17082ed03422dfc0938149282601d4a2a8c16a5b72e9c5d48f93172541061a99040a59306944aa52bf9522029455252a3a546572423c856a8c131a543044f0fa54615ac2a8847718b5117e22f8f0ea5632e5480b8bf0a113068484491a0a54714942b351c3a38630da91fd1c1187d3e9e061874a9e1f11dc618427983ae16fc13c4cafa3623e4a590cfa71e1d05e62a4817888e311c46578bb4942f120c50b85a89637154461292ab137a49b45f18c1d247e2f32574c3270aa22c844de856716222c6c4558f47142a49b43728ae9247f045c52d4caf88e202bc558822f17351ce6622945f2aa511c6238847908be2aca238c471247e1ce495192b101462ca465b86470ad622ac43892af195d2ca62928b28a5634a8c39c847125622b8a951d2a30e7311c491f92bf045e4afc05792c88bff1ce42ff52c98ad622a47d78ba51e822e7295fc0af0ad64ade4558f4725c14ac650b9240a47f11c4057923f172215ac4558f472b454a8e0578b90a5432e9c1b78b94a4d7028cac7523f88e244ac05780d7159a48fc2ae90111e16386436180c91e4a2afc3258aa4a47f15ac4558f4711523d0c56691e3247731849208baa959b48ec9a68acca47708bc5ce4acd959a405c59652298a9e154461b52258d1a30c2900cc5924822e925bac32916e9470e5f2836f186535d65e78c351f2630ca078c0f11ae93a7e03681329bf33a7c106820b1bf118de31b840496270b6c5ca46598c86191c5d444718cb2470c238845f08f22c4a8e1c6590ac212547855107a85e13ea304c6090da1326e5d292c516b1196688385251936116c22f84790cb20a0c30f8b2515b60d2c800867b0da1196664d847908be441c89583310cb22c9264dd12b0ac2326c8e1816913c61d147cb51c38ac246ae24c8f0a9937441c89583310a4a02bc89792450c76455c2a88569115222ac7a1887123562a9c7ab91c11722028c95794f1193546ae29285510ad222a47a191e323563d5c8e094f117c946ae7a191e30cb353c432c5157978a446e5609115845e2eaa64ac371279d2e3e1178237192918de31b831296d72e1c5b5868d171d444e5db867f17893a7e74f82091c1d441e89581790a9244ba878d40115813d96023946c87af11fc1eb4095934e0252713c4a7256134ae695897a9a330b8c7b24d0f85ee389a367c559257d109e28e84268a131424367474b88be1d2a232cd0f08c92c7e190939e8507346458f4277850609da391c6390e450a9e2c482a6a07f0ccc91249b58a9e26d2261c34d098525261c289489ebf0d247af47198bce1c6215dc2bb2a2540ce19d9114a05702bc157502987ba444a806c1d723411dde3bb903e93ef) (ReplayFast.packedGroup 6 0xd8a5c5c6f5041d2dbe388878896770b5c1524ac3846a08cc59d45098a122b0a566c2e9282917f648e85fd0cb61e72089d5cd0225164e174921c8a4b0d0c0094479847a31da1d2d2e90d4217ac2af42a782562dba0ecc12b0e5a2dba0cac2e7228d044e0ca856102da14944e284790a9a159445687cb115621c408985610b260e948d58331123a05a49499245054e1b942dd863b03b24c1c9fa8725059e1dbc5d393691865076631d80d703b22edc9b48b9083b308bc5d38b9d13b203245ca81d91c2127161b782ae874b164c1d286750a4a0dbc07f84790a9a15944558f470ac2126490086591e210e9608983510ac205a419794f90ac2164c1b780ff0a4a11e42a68565022605a419788ad0f9622ac7a38871074a1a5c98393f50e4a0b3c17985251aea4b6c0519241255e317431d922b0ee50e961b780ff08f2153406b83a509ca2b322c9c5930ac2405c0b4483793be05a22c9c1130b5a164c4c48593022644bc64a8525205611e42a6856511523ebc2b08499106e30d462c8f41178520de292902b08f215342b288ab1e8e22a44148faf138a2e2c41b86431e820bf417f878d1782163c372800d175d2e2e06b84791ee638424e2c525205611e42a68565115220a46188c33106e0bf417f858f02fa2f922c9c32d022644bc1b78cd31c8e091c64a8525205611e42a6856511563d1c4548faf0ac212646ba89c50b2604dc5f8812b1cd5164e2c98cdd2a812716292902b08f215342b288ab1e8e22a44148faf1716548c41b8bd905fa163c4e28bc699a73254815852508f215342b288ab1e8e22a47d78d7528663d045c58c58992b0cb42b089ab0b5a456c64a49ab9356391a64ad02b01ae149423c854d0aca22ac7a38d7509ca50ca5c5cbd724da315a0cac19522552dce12982e928dd06560ca836f192a253409b898f88e239d20cac195225e44ac089852506de158455b898f1fee49142a494f70b761b941b78b73054f49142a494f70b760a9c4f14b73923a2adc2a68567115a1f2c4558889157a2aa44ec8f5715562ad4265869312a9263e292854d256e159a1aaccd316e604145c541d98d86132a0cac195131e2ab4089836f0a4a2adc0ec8989154d07662a68567115a1f2c3f888a910520ccc55583470b5a2af42c389d90b1e03f4372824703120a420cacaad131e0ccc08982e7287900361aa833304a60c4c0ec93bd05ce4ffc0ca800d003e01b47f751198d364bca4c7c36f225e2adc55681130b5a14942a6856711563d1c4c790178ac250dc7fbc28323553e9e1768eba9eaf1bc41074a6f8bce29ba6acce3902a9298e12982e903120a2453191fe99bb030c9ab41938dca064a44fc31106160a32128c251113d32561b78ab6962b062466a491ba0c6543409048ef9fb60482089d12b022644bc477832f123653ec8ab4a5d98b608f45d5491b86de44bc477808f0ac2462409b915b23120be45ee8bf302560b4c72f48ef86de44bc0478c5f02fa1d7409b8bf302563372089c113225d1d2e62b8409847a2e9a089c36f011e102458a88a91e86471c45687cb08f2044c19792930dca1d2c385929929e22f1c410cbe70f470414855474ba5261b940478f43238e0cbc3a593f5059e05f4a928bee8e9753c4592447182562aaa204c36f0a4a15442b3808f11523d0c8e3832f29e22aaa1b8c735244d044e1b885250aa2159c4558f47022619d490086591e490e965c890171785044e292836f011e15442b388a91e86471c7fb847906e24ac41a6832f29f214941b7808f0aa2159c4548f43238e3fdc23c8371256222b43f888ab1e8e0cbc1d2932f05ce094c0898b7f034227dc39287a30cf60894919876120da4db492343a58a4a11e41d243719fee0dbc04785250aa2159c4548f43238e1024238837106ca1d2c5f68bf114ba2f1a3a5c36508f214942a8836f011e159c4548faf1e8622ac177874b18b2208461a474b88f214942a88567115e1f944558f4711523d0c3a5925b05fa54d43d4474b83ae0d3c197836f0ac22f5c19187930c763e7404b81570b260c4c061825901d6466403a8d5886e310247fb847906de023c29285510ace22a47a191c70e962fb41b88bae8e970dbc0478ff7081211c423c85250aa2159c4558f47065e0d341778c95177e2f0c952864304a61e349de93bb0dca27a448d801f11de157a238c5250aa2159c4548f43238e22ac7a3817d17da2fc47d38bee88133fdc1b7808f0a4a15442b388a91e86471c1978409231253ec2a8856711523d0c5d791e317c9102623c808f0a4a15442b388a91e86471c238834f03ae1d2c5f8813717de10241ea885117ce2f1c33d936d266a4484516474b83ae0d3c4548f43065e3ff43a588510cf602640d686531f3a02ac0d5474b929a0d3c4558f4711523ebc197852518ba2f6419187930c763e7405585930356030c04c867b0e9630ca238c4790a4a023c1d2c5510ace22a47a18b2511563d1c2388f5706961c9c5e19433176e21dc1d282e704a61b948308bb89fef14942a8856711563d1c970836f1fed42364a68aa89fef023c29285510ace22a47a191c7155614942a88567231222ac7a3894d131d3e9e7d3925a9ab312646ac4fa785fa480a67ed40f115133763968e7c90430fec33f8f7908a2137c4104c6f99fa1c9c66e4b25a38e2ebca038bee96231cb45f94ae982564c043938bf29597)) (q (ReplayFast.packedGroup 6 0x24ea8bfc32b05e650f28abc3a527c545362b0915b177e42c65539089847a2e42842caa708da2eda56cd39515b142064a690758eba3cb23f3c1eb0fcd1b862c594be84bf1b8412f503da8a20712635c0a1013e31aa40ac8150af933462418cd0a067585c0784991838e2644abf46158c2a4e72813c4a12009405e179828ca00b04ac39684e68fa704ac39687d31151252e247894a874b0e9431a84c299b731bc66d4ffd877a1e1a7fbc72d16053f0e3fa948c99db1cb46764fa785b6509a324c7270e6a2bfa128c6ed2155054e696877e81db0d2c0e983250a524c7c800953f128a22a445588b50d0e1cd432488390ff205d412880ed02a534d67968ec50ed63c820f9c1f31a693e8e9b1859a99a311b4668487b8e4e4c6a39ec73d29b115b62b6887b21093d9e07e938c8c9b18a4326426b84920d1c13546898d0a1a2442c4811902241d42dd86ca9ec757746c04f39808e0e5a787d38b2b953a5603781349bc3463c86787209aeb16ec9478676992b32548da94789a47179c2cd492f925e1c72690c005023534763348713128109c618b827106b933f6393920305c6473a672c995020614bca044c958aaa32524f6c91d0bde08923d3c7bb11b21be22e8c5d10f4d24b625389ec8d37129c7db466790e249cc4bd44cb8d3624b432a86670e02289c265494387fe261234dd2fd125a250c389869b0995333e21e843f072210040104ccd86ae53d46668a290612333c51390810b35333e37d9004999b162434d902699971954333874c99530d4c8444041867a15249248040923b2474983927f0a260492641d14f23193116230921097c714048ae8a590f391d4e1238752979b129c7874b73867625f432b8a389653128493a4b238c86378258dc2d523bd2c562aa87271eb63e8c8ea4a5b89424992154c553250509e60eb834f065a09e45d082a8940349c486286fb13a2181c2d782f929c217bc2f949e18a6e13524efc65f0da5013e37a804e83eb0ca40fa459783123d9c82896110b2d276e3a6932c938b18ec8dc49ab8926540a470c1c910ef55e487948418e062742397c72f07691f5eab78ff90da51e7e34989da8f330cb44d5466383ae0cb44ef866320661e649fa903d2a660aa447042719ec609c2052c5330c8e029496291b724711da601f897e8e87431493885bb066214ec1a781d7123e559436d914d0f7e560239cc33b0cd216d43cf4733867619a44fe472f9e7214922fec7bf237916160eb8353216114962f48fcb0449141e3a0802e86cf0ccc58a42838aca5134454411385a635d48f0408b8116044c1b7912f011e04dc25e8e74811744ac045912f066a53c2045d12b06ce44bc00981130ac2022c14184990a4a1ce42838bcc8a4b004c8978367138a022c141856b115622242b084990a9253dc372833d02262f341078c1d18f6141e61282e11f4d117ead8949f0269022e2a4833d0bfa022a1b3c36f0226004c283845f18460d9c5fb445f81fe153422f8283184e308c3eb85ad1735141e009811306de141c60f95530a9a309c22f8743260e2f345da8bf706460b742924507a25e004c08989c52afa117e3978bcc86eb0dd45b8810517010dd608081031995004e089801318510dc62a883490e6a0c64283931a8027004c08995cd17ed0d9e11f8ab08027044c1b78013183e044c2a883670a0e0c645f14367aaee33f45f1401386ce004c1b8811318460dd40898c4508be1614558437586621544089957711523d0c1ba8bb508be307439994fb18491cce45488911e861c9c7ad870b824e2dfa22fc11311523d0ca2f8c250e4e3de460d437194b6044c4e283710a522d3a1b8d57711561fe44a68b2286cf554c3994013822630a41b38013225e0dc494c8c4486e344bc1b3801306de044c0478c4506e22fdc22f8b73184a4c6425ec12b17c5117e6128dd117990dc6811956d179a041c5f143678226004c2938c268633471c0958370802721048978769067a044c1b380130e162714abb8a0111561c943938735111233945b98d1d13ee298c654822d1905004e1b383450aa2044c1b784bd2526278ca1b86070632004c22f82cf0352538225ec4bd2aee280445a87270fa23f0c66744bd999a348418b84bc86cf0cf4089836f06ce1c2c047957711523d0c5fb8b29184a0b9ca0393f517690d9e089836f067a15240479577179a22b408387cb0f362f8c372836710da30923b4c11318521cce399912f02260dbc3b48877068a0d6c089836f183e55dc5009001184e22ac39287350cf60c747a38be3128a2784175863b0dca3a5498993ac90ef044c1b7887694b70dbc0474877811e55dc5e688b50fa23f0a3b4c76914021c9c61247699a461da469047338e6621060898c288e6744bc399811306de21040479577115222ac7a18f47238e0dbc5fb8c2717c60d948c48bb5173654fcaed87250dca007c2af95c714b52106897811306de023cabb88a911563d0c7a38bf7184e3094901872705fa2c6c43b473382260dbc04787332aee22a47a191c717c60d9e1b38bf68e67044c5e6811306de023c397cc2707aa3092128c34b2a7e2104397873304a13d5ea2f80fe947f0bac51f4f419ee62b7a6bac10128d53376196943c8117491432d891d286e0cbc1a884cb0d2645fc4aa89d11ffa0784003808a99a704ac5ef4c9582561cd47ad42a382561cb41514c778616) (q (ReplayFast.packedGroup 6 0x279e033948493bb527c4bd457b8ac215ea14ec29d029526f62559376920f3e844838850931b316c5f692ab18ad252e2b0816d04c22624006493f8c8648e249dc1a50c1e073248cc3c91dd922266c58d5f09c235f23e9c2250442177c48847c58c1626323a8c48f0c1226fc4a587c483bf077c113474d9cce138477446cd83660a2a318cec5027e38fa2cace6b2aea3aea2bac2e929c5157e308861d0b3511ae2b58b3108d62c9a2a2cedd09c23982294c1a50c22073209cc3110271130e96c84fc868f386477b84491e150c161718cea852f07748454119894e04620e9c5830afe1d8a076ce211abd0036895810d055e0034076832b297903b6045912b021a0abc0068f6905ea0cac2b084c30a8a14a42af82970aea074c5a48b9501da2fca0e9c5272aee2234455834706e22eac5af81d3064e497412383048aeb0bd41959469061a53e22afca13061e426c0b442978a4e55dc4558f4709ba04dc14b8b9517e6576ca9f86e50e4a1e0a14bc5272aee22a444888ab0a9a0d1c1b8812b18862eac7ad8e5f03a60c9c14b45298a8a149cabb88ab1e8e0cac31885290b2a16a45d5934f0ea22d7a2a2cbf106e23182294c63104ee55dc4ee85951156310c4448f470aea16a45af8bab271a02dc07e8f5d0dca4142261d50900190e9661e85a9173d06465f685a9172900360458561001a15143a682e704a6022c1d295e9001a0cac26e917f098614a4abb8191115649745658b5e898745fc17382530a7e0cac9b6811720c202b48a384c3227a453c0f0858921aa007c2af81b500da1b3409a842f01ee134a3a6c08b001a15842a2808b074a57a48bf8fb30a4e55dc4548f43164a446a318cbed06e2316a1d2c00d074a18c4045934f225d18c6293957711563d1c3188ba5046e2a92318c5a9045e2aea1d2c00d011615841d28545a69e05a21d2d02318b2408c1188ba8801b022c00695e904ee55dc45488ab1e8622248bf819114e61534a038fef188626f452d832701fa4e345d5419198c224fc62e400d8ac2153400681910a4e55dc2a288a911563d0c7a39407074a456c5d54191801a022c49d852313ba151498581908a8b315c2ca8c5e832340b44548f43280e2462006c08b065615340c8878b0a4e55dc45588891e8e0e94318825305ce49742a2800d14c62d4a006c25306a20cac26e938d016e00349de89e7295a1b5c7d1454584a61e2c5cf8ba71686296c2a380fd0a8a44c2318c5272aee22a444884dd011604dc318874d1a4e2f9a3a6c54d094215d45ad9005169118c62a685272aee22a444888ab1e8e0e9431888ad0fe222249c680fd0e9a30fc2c38be68e9b149c52d93011ce918c65cf8ba7204e2e521d2c5a9064e28fa0c8c08b06561f4c1d28277188255dc455888914c609dcabb88ab11121fe462084a105ce094c1a8808b065613745d4899516ba151c89893890a8a03f498b8cf30dca0ddc145819113ce1d3431893608a8b058c876859122750e962a29267074a332c4fd47d389ba022c2a68137140e09dc62e8c4117e255dc25087d2940f4c2c73a812b17da08c45ca436f8c4a073a157c36f055d246662d823117551196232868d0d06316a232cf3b186d0dbe895810d08ca0dbc503465d8c421e221b7d085220e0dbc7b489190aa2159c4558f472a7e1c94057801d05ea1f6caed86e50cb9441e00e80af22354216057836f1ed23ece55f822f1751281e1b78f69003a24644ee80af1f6616549128a069f67316c7d98baa923309dca33852888cb44ac086891908c93fbeaf18b5e923304341b795e922fe24643c04a73957a317c5248c32923302bc3ed85272452159c4548f43123208bc5594919a3c608bc56047db954a2e745248baa88cb44bc48c80af14e611945d28ba9154a1f6c5d54fb38b2a285c56049dd98b2165463044658ac20dbc06c80d713ba045ca4484650936384478990f10d1a3cee3408c3094e702bc8ab8a73174e2e5416d82f3154a035c5ce80c91c0129ce2ae891906de2774253936d022e3f9caaa83ff0e2e51ea4eec9dd14e630c450b8ab294e70c9c2a78231147f315c4de8c3c93bb08c462c491982f21c5449d8523015e24645d28595175524ee61e8c4304fe2ad248cc1792452159c4548f43123230c42ca8c369233478c1188c5a8f873ecc88346138f861d0425d89750d1e171c2cd86130efd14a6293852916b91e0661a9447157d09de2938523188109468a28abb08d62aca0f8d5e9011504365d682512256022c0868f6906562f0c2939509178a154413b8b4514e62ee429f81f10acd09de7b48bc3065609dc5dd837129e22eba13bc5510a4e0bd41959467015e2ee45c88cbd11563d1c50a86e504ee0d3412987491fde0a2c0da878084ef0bd45d7834926361c9432e410da10a2f142a8808b1ed22f0c2938bbf065604345a28a73177214fc0f88f3b176d07c62a88a73177222ac51f89dd17760dc45d7410d8aa23da45e18bbf05ea0cac553893b13fe2e44815934f271a02dc1b88bb901fa04345d790ab069a094c37293bb05164ef40f8827713d24d1448c9110a10b022c7b4801d177e2f0c5dd85272aee22ac7a385a90b5a2e4249dcaa709062efa128d12b229a15845e0808b02d257a45e1893b172240ac9a7938d1772421407e82509277149c195832722fe2f142a892ab0ace26f45d788ab1772094c1738f47022e) (ReplayFast.packedGroup 6 0x2b0490f890b111a09442b5470d9602399457c46eb9f2a4cfa2a7c0c32019139e3868ab488af2a4422b8b44899731fc55f4179847208fc5d240af99a61cfa026c04d225501e62938a02809b01e40bc81d706a2252c02684e7225d01360bc85ad009a132c5778179015e03fc2b588ad0fe222ac045807906a22f6c2a7938d016e03f499e84e517b2161c5e3454f865a3dfc5a34179899601e4026856102f2153c39181688a9f252c2a741799296132c026912f0dd605e49498aef011e1b940be856b115a1f2c5ec89d9178d1bae265894b009a153e4da8b92899701e4026808b0a9e44bc0bc9293248a3334985808f0dca1954265825102fa1d2c2b588ad0f9601e417089d90ede2084392904912a9132e045854f225e05e404792930dca01e4666804d157a0944107856b156a22b426587cb13b22aaa2a7c54f0b5a153c81580790116075c19686eb0a4e0c8c1ea957711563d1c3c9863b26aa2282375c04d00f2153c045902b099a0d441288c5d16ba15ac9c680b7115a03f43f8858717e24cf4272454f80f244bc19794fb009a1bac46684830a9e21cc503454f92a603fc2ae86eb119a120c0458c5d17520b842b588a9115622b47d788250f96407c5f88c9b1882129c7f38c3507f2153c4cd87250f5a19ec911845093371dcc3b785fb0dca51dc60b49538dd62334130823d19a123360268251157a21cc55f46eb809a2aec3758c5889cf139c69548a198ba3dfc5ad44e583ae0cb49f08f9c80f301e4045930b09ca42c411b823184622a92272c07901164c2c0268abb177e08bc5d2445781922d4203cc079021a00340268aa9046e2f5a109c17d178d01e627285ad09ca02bc07f854d011601342b082130a4e0c8c48988cd00f20f54abb80b7114222a42418faf25de18ec61f8bc123ee30cca96868308ad2336057895701fd084e05780ff099a022c55f8c59090615ac45687f116ba2f0c62e938d05c203f42c38bf105da084a272c04d12a6007407f854d119a149c5118b2113362e4406b84e517392c8602680d71ee63862511cabb154a08c455348cd919a2afc11e8ba8919b013462c48a195761bae62b926d11fa22345028c308427035c5b08e0280f313341ea8b5a809b0d44897832f29f207c403c912f015e1e6406b8cdd059e022c9c68665150202dc07e81bf0d961b4c349848f14460ed470c88ad1e4a3bdc6ee8f210fe201340a54079a25e0cbc4a58b21040e4c1c9c893f511421c9404782cf042631cc5ed85272aee22a4456882911221fc43e5933b17b233445e78bc7164a1dcc236812b054a01e43759413119a13aa639c213094b252c5544213a25e0cbc59093f52722023c34b82130a4e0c8c1ea957711563d1c3c9863b0d9606fc74681e9174d084e4a5912f16420cbc9fa9391011e022c4ab82cf260e1c9434b835126764dfc62e8c35094a11b4abc87bf0ad6065cab988ad06261f2c0ee82130ee6034c2fa93369643252c06b8953021a2aa42728bce92a744bc1a88b210aba1ed43928c73190e254c5e0822f174d321e8978b2106a215743da872518e6561463fcb61178531ce55f895315792c8606b808f12ae2c8470c8bc307aa47da590cb2118e64ea4708846d186531ce1ea8b611c2211b41178c8696c3032461a4b21944622ac70c8f47275203249368c349447116c2b54957957e0f5455e460d964253220d4c9cd0c1e0be41a687470352337cab181c900c2096419f90310c1a04d249ccb6118e511fe740847e8ac7187c2478d17070a264c1f680650fea408494a94d288ff153423f85628ca33fdc59f45658d1a2aca141c6511446505c49c4079825615342b28283115222b406280788e1b45bc5dc46998d321c3463f87829027018409a44e7a232255a252c225037206dc36586d1086256e203cc82911221fc415284e709d60524252807910252f8e943830d055e0c1c3a0897517c64574383879a9a4f0b4ca324d058612575a66fc2c705920c240d48a2898df0e2c9b9482f98de34143968cde822704ac089404f8942013a141c54d05051f3641788310f9a2264a25420f8a9a32f429186f121d2083a66dcc051ba23172232c4651a4e2efa501c54d1405333e3d08cda8a7f14fc6674f3b8aa6472252dc52d14b50c662aa831894d714b45354c6f89ba31ba4abc33912ad3aee29793f69cd7155493c4a01a3e228025c5c52d17152c2619893f48cc757a433142af8e762c22006c2610019097e13082ae81f303e412f499f8aae267a4c1c9830f39087610e94c09cbf3dac08f4e218a864ab26fac2b326dd28ee19c8a3a8bb3155c2ec4cd1972633445d44a65954e29945a24d8b8616472a693c4652225183619889cd29ea403c32a860d2399285e60b8a17182529366dc8a4d1d1112e676b8e3b09723c8a509ca1317cd33ce5f894b718691c6e2dd871a9397272c8164ceb97b647545ec49b597ae2f3c4da8bda99a30f545d348d3ab2a234a4f6d237061627b25b3cb671e79332e9e38fbc989717b486f4aef99a22bba56fc80d0d1a19fc56f46158afe18523ffd1c70ffe37d25a4d24311e52bbe5778aea9337120c4cd4b118e4e2c425a1c04324352cc68e094b718652c9681a95da95972fc463091c7189529ce4bd89ed293e412a531c7f502c528fe129933093db1a5c4f695e684f749ac13d8b9a942748fc6214a07986631745d389b518ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34895834f065e53e4006804d0026002c0a2808f025e099c045832303560dcc293801917de2e9c55e89c118660d241698249140a11b480188ab115e3ffc4128f4710d61cc413f87910f263054379807904be113c1eb414584ce06ac045837322560034197834f020e53e45f7412f8356022c1b991fb22560034197834f29f230fa056c921274e2344adb408ba256003400581f1009a004c197834f035615442a3808b015a30d4a7c846d18ba0b842b588a9115a3d0c3f891c117e22dfc0938131025e3f0c0a340ada256002c0f881ab011e041c5f8912b011e022c006800b03e20cbc0d58551297a317461a846d0ad622a47a1885116fe19ec4f38ff5252d022e895800b03e22afa005c17b064647ec293808b225606ac2a8804d0026151c0068567128a22a445588ad0c763d0c7a387f114621e44372800b015a023c1d2819128ee0d2498e931b00f60a7407e8f48815b002c006804d002644ac0bd83230356251431d8a310aa2149c2b388ab1e8e041c0c8400b82f60c8c29381ab0aa2159c4558f470f221b94006804d002644ac4a2863b14620dcc04585470ac2069c1778145011e136c0d494771e92002c24d810f015a14fa0a2d12b0356022c0bd800d009a004c19189450c7628c429385510ace22ac7a387910dca22b43f888a91e861e2c4a581a9041e06b40a28a16841f28c42a38385269658044688440835b00340268013225605ec0d585510a4e159c4558f470646251431d8a31011622a43c888ad0fe23d0c5cc81458e1605120d4d1fb0749069e2a88ba713fe315a0bdc1a7011644ac0d5817b04ce2fb40d48c57228a25aa0d4d45f18b105ee0d3808b225606ac241856b11523d0c133817b28be33ca0bdc2670116120c2b588a91e8606ac0d4817b166208f45ca41a9890606ac04781070ad622a47a18bef0e4e3de45f241a781160034895834f035615444a5804d034e05ec0d48c59187a01042918105197a06b4506898c8353069c045826704ee120c2b588ab104a22a47a1817b035609440828b3103522fbc5f2831f041d09460268a12841f481417086f1247906b645687f111523d0c1768b7f0342049ca2081c483532e745cf8ba7240a041417086f105fa48f20d3c08b225606ac0268013001a023c08381a7090615ac4548f4304a208f40d441a7811e252c0268013001a316461e8bed034e083c62b41a785de151c4e6926729ea162c2c48747035a069c2cc426782fa44aa0d4c1ab020e44ac4a5804d00262ea45ca8b9f0082083c0d48ba684a301344cc817d1595022e89581ab009a004c006808b0646251431d8a310aa2149c2b388ab1e8e2a942d48aba8117022c895825128be2afa128c267011606ac4a5804d0026158455f8abb154a09445598abd00820c7c2b5867f05c222a445588af1e86209446a89ad10a20c04047827f09362abc74385fb03d21afa13fd489189e51da045c08b04ef44ac19794fb0019099e89581ab009a004c006902b133205f40838b0081172af413381ab0aa2022c65e846a81172a9418f88ab104a22a47a182e115662ad455d81050de2022a133c04d00260034815899912ad097e03d846d0fcd06ae00681ab22560d3c19794f9009a149c91487c918bd051603d847f04ce05120d5c1ab04be07c40268c6084bf01340d580132806341a0d5c1ab009a3184006804d0026266452e41a784b2069a0d5c04d1581069e16483530a9201342b084110966246c520897a82d70bb4a71410d83ae0d4c7f88a0b06a606ac7c6408ba47a481203cc6890b3d0036026800d021a2f145538551034e2f0c00991fb177201e45a284cd20562eec5c8935314562eca03cc00d009a2f140d38bc3021a0dcc5e091fb1772004c1918527154e01e42b18bb320ee22ac45a8f470fa21e446ac86e517620be40b5400da25e01e4026825f04ee29241a5800d04fe022c29387db179e0c7c1b98c332002251433d863b27890dce29385510f91022e03c808b009a44acaf4878084ff0d2c524902b04fe149c43d902b0ac20dc45f2816d231230ca13fca490ac205b40f88c3484ef097c026800d17ba069c6309115009a47ec6218527002601e48158c990cca0f5461b90f11832317c2b6867b2789097e0268ac10696097c55f85270aca400212fc04d0026500c03c41a7811615ec03cc04d0e464dac03c902b0e4609dc844407984be022c3918483009a15341b9827f021a13340838b450ad62ebc45588b51e8e1f446ac8bb1065e0d341bd8bc30a4e0c8c4ff80790f262e445e0863b016e4e34087935503fe4d1418881db031a069a1bdc10d009a120c2b588b50fa235645d888a91e86517c5e0846510a10dce0268bc504ef08dc39141a7834e27a4ab1425f81161c8c13b825f20560dec2a8874b021a2ee45c88cbd14ca08e408288ab115a2ec441287f10f9618345e0837323f62f0a1b9cb91063e01040d4929306e62eba306c105063e1bc464d82e104de2ebc0a3876f048e0d3417691a286f709dc8158723009a2e3c5e243738dca0dea13bc94b0e4618343d1827706e604345e189cb17711e8e391808b0c1a15343d1827f021a2ee45c88107041e299411c8baf178201040d48bb08f47120c7b786e50e9604345dc89f921563d9c5a2474b86e629242918c2a8c1b1534241804d18862f744e5860d18c22d7c43287a28e470134ae48abb154e) (ReplayFast.packedGroup 6 0x21aa48ec56b0192120a31cc639094920de13b822081db45a4076431f863e05b2049c0930625208e19e8c7b280610b44ee431f88fe0c7c3e2c1150a45198e7cc8b1e863f246441b84a50a7e0c7c12f454d8146152218fcfc11232148caf4854d2526010433195b123160c7c31cc22f0ad50c7e2a695e906620d3c18981d103ba02f419f863908f21534922864f063e0cc4a7d8527123a208c64d85610f8a28e248ec349237d198e2a692930dca0c7c169824912320cc44bd80fd260609bc411822f0ad60d3c31c831308f207441a488388c7305a4922865b25262c241a786632bd20cc431c93910d2e4c1c4f6891d14e61b5c87385e1217e0a0411186d10e3e077424a83d7136d246e17c8a3702d124660bd8aba8bff4e8482545a38b4617fa188c31120dd22861fd8463082914962929108911b55ec44688a11af924066a08d3b19e9065e0cb81c68dc704ac5f245838b062402358c6e121a9181637194810269122e0f186b11532027c5be440d881a3af4302848a922b187c24985e90bce4f5c6b1490b90863c0a468c5d721c923369358939013e2de2421c8b1008e492a358d26b15310a2617982888d5b210c83386ad0d623cba45ac237047e327a457c679023e22b69788b331c9518c63188e749157398c75981411af922a657b8b0b05ae2bfa1bad2f124d60dd23cdc79b0f3a1b6c8a442bd95160af48fe48a7831207f498a94a7134d19f6174867c8dff04dc87c80ec85170ccc12b86ff051522861e38d84911b0f4c48c485190a2308a426d2bb109921ee74d8ea709c2394225ec4bd183d21ce33787170b7a135a435c643289e3f7a433c5c11ce12196656867f197121464288cab0d06346a428c6810cfe329a421cf331e621adc789482fa81a0fca0edc55b061e075c0ed930d232d20861da91e50bd200ba323c64724051fb617187e78e4e1f6e1a293c88f93129c25781208f5b24948628701094e156429d92670a3e10844ea875715160eb424b47a385da0b1a0cfc53b033d1e4e388924a8f1b2c5c652823319f11e0617b878684233a5c76c82111c091dbe667882f19fd1d2e5a48f548e471c9c673470b89e234e428f46f3883a434c215465981f2147a323d1b51cd519161748a3e8be749c432a90c50b760cc451489350be503b60768e588acf084c0d445658cb22e6c3228c2688ef11dc61144cd906a49c42b284cd0c8e159a344c12b17d9197e02081c88ca30b4c12486f51ad519268d8878c8c1b16dc2de86d28b53190c373459f87d200f41cc400b80162a1a242c00b09091666005948e8af7002c9f6456d801632022b5c00b1779121e00584868acf002c59c456580162c72245c00b0915158e0058cf08ac3002c61d4551801630422a6c00b16ad15260058c208a7f002c5f5452780163142291c00b1571136e0058cd6899b002c56844a580162e8a241c00b185d11fe0058c5288f3002c62a446d80163322227c32906462a4a226c06f00c20fc21ebc05f270d043608683d72a820dec19c832d02cd0f5e086835303ae55041d28a0b1fe20cb4990886704b64ae40b343a58cbe5582086d00d01120f5c19c844d074a27f4086444d87ae113c22682f1201a412c033805f08d7055c819444f86a60ce40eb8ff12a824034513904b031a27f42d99338889b40348b481a106a62b341eb817d089a03fcaa0867b089e11ac236831705ba245411f8c5a88db301caa0867b19b630046018bf72a463dec428446b979208fc5eb444f955a2aa455e8dd1158111361eb833903ae062c80680892a824b94847942500be3e0c87e81fd089a06fc819444d80d64e846fa850087af2e8480643d5868a25721d2c65f02190dee0eb955d1ee10dce79388f71e590dc695d869c86970e14a4480ef1f8a50343f643018b6643f213fc27f05310a7629d8a4485330d5c8cb427fa03a49da13bc30722a9099e03283ba84bf002c5ea4251876a47942f1878682d705ac602421384262f443768bda84271bbca5a420f93161b944538ec11e3d07c63238bf6828b051423c8d0083df3d8c0f78f01079e3b520f7c3d32b5506b614c80e301d235420d5c339134e02c40fd41a994ee31720d3cac315c506460058bbd1842315453d8c2e82f7002c0f7416b97ee2fe44218b96828b08fc11c8c90825f002c5d18c21108630ba08ac00b285102b616a95268117155422640798c921942026c6811c35004e8cd95c4801b04cc261400ba25e15840b6800d009a004c03c80191296002c5c981f117b60c9c293832f069e2f742a8812f011625142b388ab1e8e285437280ad011e51dc5e78bcb04be030ca49811529f22f6208ac00b129601345ee85510ace22a47a1832f0026151c00692ab178e05ac0b18115028905ae0598145a5ca2dfa056c00d009a004c03c80191296002c5c981f117b62f742a885270ace22ac7a38a150dca22a44488327128a18ec197812f01160dc45e394bd17b21c9c5e780ad1796097c79d80c3024e05aa097c08b001a013400980790032002c4a5812f04722e4a097c00d009a004c03c80190016252c5e48bdd17a22e4c1a7832f03e2154465e8bdb11560c9c7a394f919d501e62b093f1025e002c4a5808b00f215445eb8bc913fe2e4c8158371042504be005894b01162f6c0268013001a26644a5800b172608f45eb408b8016129203cc00b129601345ee400bab9a)) (q (ReplayFast.packedGroup 6 0x1e1c2da800b0a720b5428e84a70be63232005c2ef069a09841998b4d0202002c3a4833329e20cb424580bf0b0e047c6d445879f962a2a005c7490f0e1e0c2da874f0016125c492400b8666002c48a87208af309841998579023e15444118c1505c20bb47154579982a1544141880111fe0ccc5a68f6d0f5a305a16ac2ef0e924fec3c342838b0e15e416a855104c21ff443a83330f1a30548c482ef155e2e6460593a5181212449958283213e486c2d595c1219628623c6c333169a53442bc45878b0e15e43c580ff0af21fec4458b8b1819161e16a858705de1d24945458786662d342bc880111fe3db460a457985aa10d460b42d58af20b540098c1685ab15e45f0824906662d3419082610ff6209c2a88c1505aa24a42c388230fda34422c3cc150af22f842a882610ff6209c3f88333169a14dc3c68101163e161c37290c51086344a3c6d5e9182d15e62bc878b17c215443fb8c091052286c4f880ff1ebe30622bcc333169a1e2c5f0855104c21fec41387f71052101c58f86e50dde30544b08261066614dc2bc878d1087156492588431216046c2c091ae8f1b306408380fe8af310ac4f7801d0e4a03fc1538bb28a2f0284a7e44f5aa665532266c00b17e90cce0058bf502ca154218ac4a71f69064e812954280172abc4ba93f1001627bc27a400b98322abc4ae896b182e2abc2668315169a002c609801912e9002e557833300162f847a9897480170ccc18a8b4d099a295416b88451e86471c0058c1318123054298862105ee064c4f5433392e22f2a18ac971155e4fc44c68be10a2e30542bc898b062a18840a6833305ee4edc9a1859700c6025ca9993c30c76229a2bcc98d17c2145c60a8971099a0d6c5eb833303120bdc3c689af0b2d145e29a831d068a4fc41ad82d90af2145c53694632922155437280fd0e7e492c686498d933625c455793f1131a267460a8621134e0c5618a8cc4934f1994425499d931a40bc1a293f106b621144238f431e8e480c7a5873f138647ca4cdc971099a2f5c4c6c2e91391262e248899c92e325ac60b8aaf12e225d61198bb292e3436c5a68917181a1334609834502aa211c7a383390032075c6048a4b0a62221c9f2863b0dca3dc405590c109ad25ae2668c1327e247c4557895d84722e6247ac31d0429002e130800b068a0b8ca31853d066a0d6c39f8559181a045c25388f492af0b6c3948fa724aa2394282943887ff1d941ff81370eba43e473e49559e563c843b38f2c92a7392c72687671c85252e009904e88db1e0c9f58786862b0c6c98487f9108e0d1411f8239046614cc18a8be1241611b45eb8c9718d247c40864915981a2d3448a8bf50a5e4314372866329be2f8248ac5af1795238694c81669047059452f47ed9c92431232fc39307322d0c995464f8a2a57f2303c5591a910d66549926b16e109ee6358ac483c309ec95f8ab080271e2c3548607063e28040094041a4d62e0404f8c7c8027059c0f0878b0d52181c18f91f10b5e500c92292930082278c94c81650c9e1bec3be879f00262c4c0d28b6509262382009c33d002507863c586a90c0e0c7c8f885af03c20d64922929313c61b1c3c385ef29c10d660b3878b0d52181c500831e83c3197c64e401386b21fb44bd888503c2004a3f6d5b11905181e411865b0c9e27a43f689e30c0e0bc43c347ed8fda28040b34823904614eca114823a4ce49140b3465f8f161aa432f831f0fdb537c0b647099e1e4dca32fc94b0cb61fb48f88709246a1bec50e8a010b5e197c0b347098e120cf419881668e131c244a5866123e216bc4738a0102ce208c45c93288e13252c33092350e121bec48a89d0929749144b84839976608bc5cc47ed8c0e1b044f189708917122c5b1416fa48a57b4896816e8f87125c53c418da4fe1d044ba86130fda1b1434787c3210e1dfc8d7903102660724037928d031a4fe23f6c74112ea140427f86c50d1e3f2c88484ad0efe166c2e181c889eb304c266c23f155d12ce29e82031e9a156c2d792932532491437d8497084210c428f897b01e610b4259813317c510d619894f0854b45f475242158aaa1fb20efc62f27a5057e21a81b9036e0a941fa914309ea44cc0dc81b7054a0fd48a182b500da04cc3df8fc51f8e421c21a84f507ee252c0d88fc902be2b4c0ef81672b320bcc17c8361062615cc4928cd5042a14ec46e95cb25e21b4459984cd1c89077e00b853d26524f4c18381de82bf4fcc0af95b102ba4f4c214933e8f4b1af47974435837206dc15283f5228613bc27a83f70f4a10d415a806d1f8a05a42a3816306c205b23d2c1b9036e0a941fa82b500da252c3d28fc883bf101431981de8f4b0ad40368fc702661efc0b683612b320c4c29181d72b622b4a152c1b703721e9415244f7872e36dc1ca42a59f96254c15a806d2286066409388390e4a13dc2a88be1059e0a9441587f90ae614ec29b8c17266630324a9c2b500da450c41c84f70aa241ac5a6494b836e450c0dc82b500da52542f885ef111a20e609980f709f615642a847c38aba01b43e180f702651e967e5888c87ff0ffc6708d1487ff1c9c3968ce28543213c2e088b3098a0ffc1cb40ad8e520d2416a82491e8620a405688390f4a0a842b581d124dd251618f86a902f51d4e4ec87530b1d06561958194927353247c090a8924301ac893486b8a6a) (q (ReplayFast.packedGroup 6 0x31041a28839105e241448687d12a36006c5e882cf142120e63328c410ac2025c55a8233233a2ee440081d7131623fc79f85671e9520be2b084910cca10f40ff8c2b22fa155c3d4867b26b1209e61e8823847e2ad2410cf5917a120367e783a68fdb123481047e78ab2156c1b947b7873e382a3ced1250f3a27823d5c6d71a451e762f388b28f2f2a24794479194de1eda3c6c03d0c060e523a0cef31e0e0f0476d46038a6e43ba150c559054247f22a2c5451d990efe2aa87e680fb0efc03e4487877e121a1d4c3bf07510e9e1df83a687a30efc301400b87a2002a23ac475001511a6234800a88cf119c005445d88ba002a240c48100150f3e1e7800a879b0f3400543cb8796002a1e4c3c900150f1e1e3800a878b0f1400543c38786002a1e0c3c100150e8e1d1800a87430e8400543d387a6002a2fdc5fb001518de31b8eec8aa33f4c2a842d985b25242272c34f09c91c1e3d08ade82730c3409c4615891e1852153c2f3054d0af62ac82bc881b0f34206428986560a22323c531127d184e00e88208b470d1432345418a82168a2d7c05511a10c0636083008b3f13c47df45698b6e167a0cfc19f0f89141e2d787c483eb14d40fa421d86ae087209cc7dd027112ee84895e503dd12ce2db8f3888b30044690437d88221c72157cf570e7d0a8629b8559128e129c92585ed09a63f5400282a0831b1cfc45280fe803b1d0400e86130ad2141c9449287061e11640c689f11f4a0df48c790cf09661c843bf8ac926aa14220c6c56908b214f49438307061a4a242838f4d0aba06343c68c7b252649145f184b310d20abc38389830aee2b24257882e831b15a42ae84590a7a15cc7a684bb18da06323c6c5692512141c30987410f1a002c312877f06fa37823c6c5690aba116429e8573077e125a3b8c49703dd1d3e88690fe88b300740b3437d8ad24a24283855d0e820df429b8a8b094e433c426445588b2143422a46138c261f121fbc3f71d6d1c1684984a72799184e30992890a0e00743a087811592343c28446ff8f3a287c3cb469b8e7e499c07f417b82f6148a0c1c73b242502b60c185050f2202b447946379cda138478f45f183ae0cb41a783128b9b4d7c5bd458d8dfe2aea2bcc6370a3d13a62748ffd0aca1e22274c06101de04cc83682f12a2911de077862508ee0be40b294c316de4b9a23bc47709d215961f984cd091a4502274c0ef077a01bc3c382ef026511de3c482ef05ea059408f892f0a6e1a6a03dc07b00150bf62c68a5b0dda14b417e888b11f21e42078c56508ed03b69c282fa809317140248fcb01da0f6429190570ae601c62f88071135103b607684e9012e3f2c1ec81b11d6e03a407840ed9f960f642f885cd1aae03b4274cfcb07b206c42f885cd15a60d6427483f701ce03a42f885cd1a9513a688788be86b313a4acb40ed9f9606c42f885cd0e0a15e407640f19f960f640d885c50be217340d68d450e9e0e148b480f106b225b23a7d08f22d203c2382c0890b8a43044b6838506b306248c8427b84f60d6237fcadf101a1a0c572468ba3ee2af2343c03d0ac517ce3408b8883e7219434081f28ba30b8c0a445a38e024d921fbd4af1b0107be0f783f70015161e299866288e711cc0054579827e05046ad441b8a66106c0a845639206219c1cb45519192437c110439f873e002a285c60d073513ae03c8ab689b7478408091a885a7158c16984da89d303a40728dc0899b0fd4251c88d0015122e3068398886701bc89343f187e2569400543ffab76002a1bcc37900150cce5468e64852313ac28584e8851b024421942838aaa1c9c92a4257a2ea55520c1c3490ba1053e1a489568017002c26641198cca1244af7400b8aa2002c1998b4d029e305ca668bcb283203f49998c0d07fe30541418c19233a025c1948aaf2612027c6048b990cfa10ac20e85e70ab6060c1ff90a30cd6492c08c82a11995060e215841d0bce0d44195870504ae0a4414681bf134e060a1ffc5370e220bd449e8f490f120a3c0e086fe85071e840058333169a053c60b9333181a53345e583290aa20a0c6098aaf26123024248892507fd0a0e0a78c1706662d34005919d012e506407e94cd17962abc9a48b9905e6526a0a7c00b06662d340a78bcb20463034081899517324c2c604941f155d053e0058333169a0c848f081010a66053c604930b05062e62005c00b1796154424588a51832265c86286e50a760cc43fd87cb11161fdc7a18333169a51c48118c15181a040c29784bf288a142c2518989176647a42bc94f117c115e6394924f05b61eac3b8868b0d0e168a245c80111fe0ccc5a68c171e961b940058bcb155e262417982a710710ffe4a683fe85ab52b44aa42a7831257ea141c09f155d002e24582d500160a0c40088ff0fee20a47a18333169a305c6098c0f054e30647af93ef1eaa2f845d98b9905de247a153c2d50aa21fec445848b182e002c6078b8b181a1fdc414842b083a3d343928be1054e2ecc17c869889170b5400587fb111615441998b4d218a517c3728c0f1d76303216ac00b0aa21fec60a82d5182e229460c87cb218a1b944368c0e85ab200447f83331eda2d32005c333169a1fec413800b17c20b5460a8b1f0aa21b9437790c5182d0b5600e800b17c20a0c3fb8f4318263064a5b8c0a801715442ac828304c215e417787490f06) (ReplayFast.packedGroup 6 0x59454d9053245a2bac59382f314fe095a4b5c61d0902148c30e8467090216cc2da912d1659259e3c384f92065258679c907912bb15fc4abc7b5001e3f523aac4a70ab2242c458857f0f6a003c7ea84fd09f61d547e249459da6360c0058f0c927f251449f83cf079a35ca4a2cead1ade002c75c493f9ada0f4c75849159b123c141e983cf07923c6c76c90bb1de118662bf861918dd240e1ff8903122924be49783c1079235e2497cd7f079e3b3a48acf191dde0f2c6c341f1972e07c460040938126147a37fc58b0afe459437f47fd8ffa322a477c2e90cf11ed62c0838f08091e463c887b490ff040c0828b4690fb3c841e98f0a905b3b7c78583cf1b190b567ee82d51fa91f962fd87728f8b0e7c148414980f605223d9c09927051e9629991ac8abb0cd4898454d8a46149c29f87c504be11e44a280ad8e521bbc19180ac85a70b8416945438c5a1eaa252cd8d1dee0f2c79044959b060f147754297891a0e144c983ed03de019404087f500424084048829688ff1aec3d2426f83ae0d4c7a988ee84db107c83c41fd860e43320ecc099092906468b689f48133124c0b4809902fa2452097c4ab09a90266249853f09261f1412f81fd09261aa418f848f0a46116c13680990a9212941fd854d1cf50266249848f025e076448a81fd065e148c04c80d7123a06441a8925f04de15ac2bd81370fc90646249852303b204bc04c848f032109be354831f29f215ac29385490a622c6c23c943d24be1ecc2bd813721ce37ca04cc32f069e026451d93f484db124c24141fd83fa124c3e2825e83fb1b9448a84930d520c7c37792d50a4d07662498168825f124c48a812f08fe123c291917f0cf61a5c12f83510d1e1b0c35480d7123a091c2b584830a9218e4293831f0a7e0cb40b48cdd0dde1e2c19181d92a22152c2a987b501fe51ec1d284f51c423d3c14581051bd1076612482e110fa21fc412882d04de09b40ec8105030203fc14581fd0aba150c253889488ff55f40b4424782fa05a2097c493091e148c0c889150d86124c247891b02d21f141a7832f06c60b3c9228527025e075c2f881fd048e060412f854908fe14c41918f8e825f0bb429186a9025e0c7a48ac49302d9240607b940c91a30d4c0eb942a91671564af048a7911a038c3a6c74d1e11223670b8ded09c2382a131c2631c6d220e30695bc90db22fc8194869a2ce1b1411245c7802627bc4c3861f289218248348691040a2e142e386fd2a85219e81c9018906f45b40eb883690cb383470583c71c2521067028e0b0786384a211cdd71b8e0f0c6e5408d811a108a0cfc841033d00564ed868f0029213636f875890733c7c1e18edc905f4bd465182371a010a3629b84a723fa0a3428f47fd92021ff43938cf68847108c2024823850210b2410c5591fcd1cde327903689eb055c27a429f94420a7c39b44879106121a40bc15729411cae00283988bef17dc39587728ffb1cb448047e58fca08341048e528fcb37ac1058df08f2f396475984e11d851e563068f828db71e5c7794665836e06e426645ad892629e22cbc4112b82440a2b0c12b0dc603245d745358f121e1c3d586d086cb0d948c4939a89cf261ca2490690c5a1eaca2b428b8ac2006c5fd8535187a139c620816516a60a2c5cf804d187e414c5e882f30312165c4bf91d70cca00fa29ac4e71882158400d8bfb02ca2d4c0268c3f156a414c5e882f328e620ba273c56100362fec1458b9f156a47c43a1882f18790a2e145822f15690a2e026801b17f615845dc834f0516310429d8331114a431493894f118861b942dd898902ca2f9c38f8bd116a60d241248b1f102e1b6a145c01b17f62ee40268ab50ac21e2c0b2898916a6159c9d7404d80362fec2b0804d1886156c452816524a600746208b5317ce30e429a828b177226240898bd08517006c5fd804d18862ad42d6822f173d01361458c3d00362fec55a804d18820cc4a7d882e809b006c5fd856110420a2c61e87a100362fec17c8ab526922e7c48f8bb901b2035c273804c8517006c5fd82f90ac22ad40098c4102ca2d4c1458c1d283602843fe87e510ea1e5422d849300f630ac07593a509ce247c5cf479580362fec55a8013188215840b28b5305163074a0d87fd10ea50ec31d851718550a2e0098c410ac2006c5fd816516a60ca429a862105f22ad42488a1b13161b4461c8b9f0cf64a6c3fb88011e8623fca3c879517cd006e4118c3d00362ad41458239173d0a2e4218c3f104630f40098c410a622134145883918850a2e31d8843187e208c61e801318822ad41a2888717a208cc17b93b703122ee40d2828a909b208c61e8843187e004c620831d0c4250ec365845b0cf630ac1fd883918860d1446791db05ba0b5c2738bd127d22f9a41cc823187a2ad441c856090872ad4421823f187920e64f78838908715844218c4313de2132421c8430037006c60e484d90722ad200dcab5047208cc00d8b9f177200645a94843956a1584203823904662e7c5dc91f1021a31045f3831d05b230aa00dcab50ac208fc11c8233187a2e7c5dc801b13de310a41cc233177120be11b8bb8904f24148e9482182ca2d4a145c28b0ca5006e2b0801b23e2209a00dcc41068a20844178c1d18820d1400d88ff1e964b8c372863b12ce42f455a401b8fa2200400d919d059e025c2cb482f904e)))) (q (q (ReplayFast.packedGroup 6 0x8a62918013009a14dc1148a090132187c8348519138e562c8c48aaa8453004c0268ab1157e2acc55583fb08ba46243d28aa482270be432e404d956214cc0898229009a2b0455983fb054a0bd4388865c854b148c55985570a6e053455491e10cc61fdc372882910763d7c24f8ab713c23edc2ac8459212647f450487451fa908a6291804d28be2aec0898295156208a417a87110f121e0c2f082a501fa08c2152c5370f26541c992422995520404118404d84520132118c5a9157d08a608184b905ea0cac25a82950a460534558898904620d94a7c80bf061a13cc1528379045207846d34229a94208a2279c2f526fa139a114c621117208a450c8fc9256650d2118c4b90a0e262455382f5065612d40a68abb04620a9c0c4870f0ed2469a25cc4b9155213cc37a8abe89e7161c55844b98a462ac429990c50dca198c5544113956214cca84801d156e044c554449ba94222e2220c9c70a690c1e01489d685470d0415142e5a396089418581b727e909e613c891e85bf04f46d9424392ca090a139c537085610742ad84a728f646bc496879d080a1d5400387170235095e0eb91950441082676f8ec51dee0f0c0e18f20833b01744064187a196257a049c0930af105c620f804720f2566a0b0c30b060e072413981cc8293067443183a6811b3b5c78c83c31ddd00a60a4808d0b6e185c30e817b005206ec7e584948053023401481490c2e187430d85b91d0e16dc2da857f0b3a3b4c75095f7006a061c40186a302c205c48678207230e3bac884882c82e349dc78980d70b5e38420b0c6a30b6a3c542d98f110b723a1c0b8857f0b3a23c478985d70c5216bc3dd8e110daa41f478b8eeb2c363e1a046c1612966023430b8abb05be1abc7938f8304ae433a0b0c08d0c2e2aec16f861d0c36058447886af1e4d05860468523041206ec0b085b30b6a44b430e8617092e0b7c30d85b90b6e142412b8dff1e5636e456a8ad70dda2b3a12bc2090c3a00dc8188617011a148c12b81bb02c20d5c87985230b6616d489680290b7216dc30d94e304424dfc9cc88b1166622a476542df8b6616d479a85b300523b1c30b85b3041206ec16f8eab040e082c8678f3285bf18742d985b70b7208240dd857f22123aac7718ef91d1e07a48c342098c3a16dc0bf80290c3a45cc9fe408d8b6e187404682091d523f2c0bf4209811a0b920f4c0350d49066663f939528c6210a0bfcd8d12e23b7a0b0c0290b72185c30e841d219e4fd40bf81c4811b185c30e80290b7216dc2d9808d02c105fe43b81fc82c306640e2849b092e14e470c805f028b412c7ec8440811b066430d80c3011a47dc01485b30c2e186c40481fd27ea0512046c199041202340b080c30afe187401485b9038a442430b8497093616dc2d985b5225a05fc7c190cf101207f41ab822127ea4e640f4823f18f2319c3778e931dce373477e41e9992631d45eb82df297105fe10480c3033216e42db85b3044a07a46328cb7296605fc8eb80b717ae414c2e641e98d5e3bec7728a611d21058606180290b72185c30e849b0b6616d430d81e9047a08e425c822503fa3e0c738835702c208849cc8bd727ea283c681408d8412030c2bf861d033200a42dc81c52212185c2db85b30b6a023411e84b9044a3e0c1ab8221273257c45eb44b9847a3d020b0c23d03c6051465a812383fa4fd2046ceef1dae373474440298b66070c4bf898d005203846c8402992fe02341048028811b16cc4c681b91d4500a62da85b3131a3c8c4ba859d0c3a16cc2dc81c312da26344b5857f1faa361c014808d0706216c3e38e89006205840c38e3b1bb209840ab8458811b18742d9896d131a45cc73789750c3a16d42d985b9038625b44c695e5123225fc2bf8fd51b0e16dc091808d1d11048e25a88030fbe021425c88171bb1023625a80290afe3f5400884dd0b0216740b0818704c21ba4378829f1e6e13cc27684b91bb20234091429f8bb60a7a4c6c98d038636324c6c5b91d1a25fc0dc80e11d5224644b691670b66185c0f48fe51e4e433c4048aa492ff24644b691671c3125d62db8ede92db16dc76f861d12da25c61e28ef692db070c6be81b9038625c44b68d6892e3200c0e185b90b6625c45348d8692e3070c6b3496d80ba1a8c8c39097040e070c30b90cf1b2525ae20386171232187424b43ab80ba0eaa48cc1c30b6e18744164495892a3b42417d0c323c920260fe89fc89b320bc5858ae1046a2aea200c6ef195d095e0178299219d052612b86170c3a0524611847515750526200861d04ae185c55d84690b6616dc22d843d0b72038c0748ee3029232140f48d6522b237da0a4c2570c2e2aec30d85b30b6e116c48c861d08d234bc21e80970b7216d405b8f6f170e34c4194919d196220043f788ff23aa3db46948bd7116205fc17480ff059e33a409581488803186c2d985b708b6185c12b861d157611a4697843d0b7216d42bf859d079e0f04071880909b210048848ef890133a14884907d1a9d136604b8407006a07a45348c85101202dc7b78fe1170e34c41c193c123a110061e78d9084af1874233847309022c6430e848112d6119c22d85b70b6616d430d9351087a095c582848108ce2cac24084670bea0b8c2008f9f164d100685084d884af1874240861b08ce16cc2db845b0a462cac8918401087a4d4484f896b0b6a) (ReplayFast.packedGroup 6 0xbec0b685e3039905b6022816d0302059411589990672481c13c818b07be0bec65d82730e7e04dc3ae847d035a0b4e03c84711cb909ce022853d0ab20ebc13982a5998646bc8de42798302059411582fb039909ce02285590a7a34742538541256a147c2cd8403136d05b6022818102ca08ac17d8cbb133247c41398279082605b213cc04504e60bec65d91f10bc605b2139c045067215dc99a8562845708ac13c850304e509e6022829d0bd24a641d8818b0bfa51f2139c04504560a744cc92990aee47c42f187708457011414e858913324a642bb853d158e485c8f8818102ca08ac135877d0bc2493413787c3026d09be28088ab0e7e22241e2854484570114137829d045651f2137c33f2532017c2fe422b808a14f419c81650302266494c8577067e08ac14e860f0b1217243b291f103c6291c3c38497037a01fc8de826f0ab246ba137c73f026e18dc72785a50c02231440292f70a8908ae022829d0c1e485c53c93d70e7e04dc879947d10ca291c31b887b0a8a110c3a64181808a075c1a98181133209bc94c829d0aee09cc19f95790456177c2f4826a84e701141378181053a266494c85770b0a0d4c0eb91bd04463f4c46885df04d509be02281810b0a0d4c0eb956506723fc429e954103164034399826f0f3601142c2818b201a55044cc8cbf0672481c8f881d706a63fc40bd855111ee0b241528279067209ca152c1bf0bbe1baa139c04500be09cc2b79215098a09aa13cc04523e20ce405881ab12f606fc0de8273092e159490a4273808a0fc41fa856284df011419c806723321ee48de8a59057906060c0938d021909ae1f983fe84bf088c4908220848f00d41c041d99fae0eec1ff41d1808a14f4210890e830301140eb835306723fc408695410316403400c80b71f12289c7b892ff1f9a177c137829710ee12920bed10b008905ee0228559051905b624b893e82cb0594022c0450a4505a6388947482b700a4313411d851e44a408e4145873e398a0a1c61713bd04562de81ee815b0c741a2835d2906211c28293b4808b05a40a18145015a04540bd816d0d520c7c3c5825f0a7e149c377817d0d2e27ec92f881102d2166409b804502b6358404c887705c905f60a2854d02d9056e0b6817b015a1a5c368925f09060cbc022857b026e50f40e1862308d235720a2c16d123602b60568638828705f40b640ad82da091c0564141813228ca056c17b015a05b40b4832d29f20c3c84d94fb0c420be4aa581d9241a1b442f38786815b14fc0bd86a9063e05b408a80ad0f3215ac139825f064605040b4938d1502426c07e818103a209aa0a0c16d02f602b43cc81d901ae24742418a850a9102b629f811504be149c23c817b0d520c7c056816c826304ac9808bf317e20bf45f34045808a04c409b81410286055c228414382ca123c03d4141808a04c409b814102ca01ec24780e901ca36c2098c1650262050c0a28157092a03848b48de6828b050c0a0827902b605140728db284f303946d4413185da04c402280e10dee38020a2c045065e121c8218162826301d4098414182ca011403a8127028215ec176813188d6370a059c1ad0bfe0d62034c06b1fb101160b2811500f60a94169807504f20bb403480b30262443c0e281cd008a49ea098c2ed00f601d424a813101ca051482e8761034253aa0a2cd4d013215b433a8dd8816701d416982a500f6059408a806904f2043406b406985da01a405b80d70a521392034c547065e0bb40a2898102c61fd40598069250a4e820a2c2ed093201142d5927b2afe4e840a2449985da443c0e242a582ca01ec0bd80990549121e03a95b885a705941698486892b01ec228848f813205ea243c07503b20a9445f845102ae03a4a9d445180ea03a4a9c42d382ca05ec16987bf02ca045403a832f08a201ec3118547099a07bc03583851fda298a169c2a505a61146247807a85a705940bd42a580ea355a0ecc1d9093109e6197878b02ca53c40bd86a9063d09ce169825e8123121c1d34089812202247d8405580aa4292118c5bd0ee907ce2579036834f069c119823f196d066e0f9819a84531a2c70e400b9b1a3b7c0058f2083eb00a47c540cb925e125204dc0570136032c5608aab051624a48bf8aa88197148c29b804d029a2ac4560855b083a0d4421586930d1e2824559845d07f61e94552832d04e64dfc8518a3d0dbe318c189405780ae148c194804d0136032c555872905b646ec1458537094e07d44138ab281972aac55b87a10eba13ac09581371cf9026e0268abc80af015c55d804d0196026c55340cb929a2aa455e8f6d11e63d0c8f18ab281370534558809b0c9609e4552409b8dce0404846405795622acc194925b11f6235443a88f31f5e3d0c321853307f6118433f855710d63de42ec91e31aa6484441d86bf08a2026c1e184df00ae032c3f083a8809b0a941148abb15620134a2f823101fa040449e8aa8809b013455542a5809a2aac15282291576053455892f129be08c21b2c67f15650a961148abb1562141c1458103046108a60268229129a2aaa114c229002601340a68ab125e20a941b28afd15ce2c041bc86f50982223c40094cc86cb148c0a6918906ca188436981e11b7d0d961149189002635d408942a58452004c02685230c3e41a431d82a505de46246ba8788854b2bf457389391601)) (q (ReplayFast.packedGroup 6 0x3cc3128f9b099a012466a836f214207cc0af86ce81e7011403485590a7a008c0d2829d0346062c19c81d7149607bc0da8029267e06ac069c1df0cdd01ae02280d300d6008c0d0813700d20a640d281a302ca0ce40eb818101f203cc0e8935481e740cc07982050c4a03da0c0c04501a601a414c8023034a06840dd820481f3068409b81a30672075c07c80b719aa23240da84cc81f340cc07981ef1f3603de46f826e81e7292c8a08e2481a70114035802300d2069414e83390a7a06dc0d881b919aa4cfc05b80d30cca07bc0388fb503e5034e0699379119209aa069c045016e14f42b78fb480d7011401181a100d2069414e81a303160ce40eb851d01f20c4c10c8095095612c403581b103724cfcaa1877e80d7011428e85190a7a11b2034c023034a068c0d0818b02ca0ce40eb8cbb05f601a407980d30a3a0c4c10c8095095e03dc258876300d5034e022802300d206840b2818b0346034ca1f875d0ab2164429e818109fa3f14099938d235d06060228069004606843ae855902ca0bec0c5853d09f215cc43093fc81a7011417d8cbb01a604dc7e2855909f6060443093d4830347e402240d381a60112079c04500d2008c0d0816505f632ec0d281a30672075c18680f9057603cc7ed92571cbe251c464831e81e7011419c9329016209743ad80d380d6156427f406b838a1cfa034c0450046068419c8e4701f201a49949277008a156c9484069808a01a419c8e4706ae156c9038023034606840eb8fdb24ae02c41bd8ffa80d3011419c8e470ab6008c0d0821d271a495c7fd40238302059401182fb19763b12011c0d300464f54022818101e6421c831806b0ab23f149ba87c900d2008c29e895b126a4aec11240f38046034c9fe406980d6008c06981810672075c436932700d203cc2538e5e80d301142ac853d206e01a428f416d97ee190c600406b8046034c0c08165067205b49c6806b026e1cfc0fb8d5f0256334c5e382dd1ae105b60c0813702ca1cfc01180d3067240cc035816d1abe07de0fd81f715822ab43ff8aa883f72aac0fbd4e900f505b60c0813702ca1cfc069816d067212f40958cd3178e2fc49b8853108d63df4443406b808a0a6492b8e4680470114069818102ca0ce40119329271a01ac0fd81c903ee091409b89d2848b011419c853d0ade4ca41228e7f07b23d243bc8a8a848b09ac15283af044a4b0c05841f7808a07240fb940b0ade0ce40eb8a4b04d6125c39789f5278a12b494841fb8c4a188424b406b80d63e6c416406b808a4e3419c932903ae292c0f9862507ea07240fb943b124a1cfc09b825f2a720c340fd9209016201ac6ab41fb88e22aec35d86bd1ced008e0b2833903ae09cc85081fb037e034c0f784cd03ae0ce40b290a103f6062c0c08023264e1efc090880b02f6312c3bf4023808a07bc26683391ee2075c0fd853d04061d940f1814d040e2b4c11292ff0d52262c52591830ae62494822873f08e2357c13c8def1b6a0914042802325d6207213cc3d1118e207c1224273808a09cc3128493091a09e2152c3d7209509e602280d32816062c0b68165067214f4850856f1ee20dec89f866f044a18bc3df851f02421f2426390df04d509ce0b281810316034c19c81d7214207ec7b892ed037e09ac139849703a21f243974273808a15bc85088370e5e22fc70482238f9213fa0f9d37923064cfa0c8c3c31cc5034e0b2819103020ce40eb80d303e63dc499f947f037a070411083570446083e032912683e701140698191030207cc0b681650672075c1078cd5016e4284a3f83010442071c1868357059e323c8b68b130c9e03ec058807f076a0114327878d0411083e069818b02ca06440c081d7037a070410790f3212209ca107c1c1037a034c0c5816503221cfc0c081f30672075c03f9127041e09ce1108357044708ac3c38b8527b5083e0eb821f0f7e0c4c1b692d304e5034e022818b02ca064439f818103e605b419c81d7044a088c02f90f328fe034c7ec9305265207ec2df8f71110a1fb40de81c1041e15bc368866f227e164486f8763040a09ce65d8796841f0114a3f805f01a622148798fd90fda14f483c851f0992083c1f68493227e0814115ccbb063d083e02f873f10c23ee462585c9227e1e1410786a919764c0472d8e551b56404c72b4191808a06040f9853d0ab2064401c87c909fa21842b94191808a0ce4994853d28fe4e342ac818103e6075c112822123020c34684851f095a0114032807f032206f439b933f22da125a0c8c045044a1cdc24b92cd276206420f9c045067204dc480940d0ab203bc3df9329252208920b6c04503020ce429e8999045605b40f9855904e62404a0680610a3e03bc994904b23020892139c045133207cc139850304f109ce022833f00fe0a94aff83dd075a09ca152c0450ab214f415242799c4e40da0f9c04502ca0bec65d8339240e47c439f81370eba0716169875d026e071472e8cd3047e1a220e2c76f047e1ff20b6c04502da06040b2822b05f632ec4cc8339240e14f418f855904f21ce40c581c503e60cbc54584a70bc224aa197c0450ab20ce4831932903ee25046598e2283e701142ac81f3206647f4090431f8e7e04dc3ae879684f301142ac853d04d615dc54595ff0e16003c484416d808a06040b2822b05f647c40b690bb039905b60c081650456) (q (ReplayFast.packedGroup 6 0xf046d7426384f6098c108873f074706ac1d0cff302bd0e5614d8fd1094e06ac0d2851f12ba0e5c79c80050a790a6e7fc839312ca0e542bf92fb099909ee234845d1561098e108826f03560a6c0658089038607042818e870706057c28a80d301e650b402489cf00c243dc3bb8083051e098c00490fb06c60cb413d8dce870706ac1c1429b83560a6c266896507070694a2d429b80d23fe2137c0ff01a60cc413784931eca1254208953884df2adc04780cb139e21dc5fe4211873e3ba20f4cdfb15b500d6310826f0166057c0d5854704223bdc20383a303d20f0406581c3037607042818e9d1d0e00d42d883a11e120a6c4078855100a0e0c8b19161096a373c8538e3487431d74870829510a61d020f4c3a10782032c3a68e6721c21d040e181bb0382140c74e8e8703d2457a108c0cb1d9e02cc0af821d0a361b04246947f03760894768821125ba38122a3c21d0cc203fa21ec23f081708d455342659ee62aea131c26504c5030e061843d08162ac40718bfc8a830f0c790453f97f211bc600453d834a12e400391ee8a7711bc611453988ce11a455d431583560c5229bcb5b184a227461945358356056c0fa8f1c8a532d6c3738c5c8a4f0ec484a45238b763eb228ec4a7096101060208b670de209ea18ac1a5062914168fa8bf88a073acc75b84fd87823aba044c0891da23b341e38ed48113022477483c31e0102261e083cd1dd90116044804489e713cc02244f79f520112274c7e70089139eaff804489cb1cdc0224297852e011200ac0150089046608c804489bf16b402244c989ce0112263d037008913063f680448973180c02244b1a24a0112257c821008912b64598044851b0a3402244998b8e0112038c071008911de23b804485430a8402244958d0e0112249c5630089124650d8044891f13a4022448d9f560112243c9e10089120e90a804488f3276c022446da00e0112235c9a7008906360c6804488a3193c022442b8cbe0112212c4f700890af615e8044884329e4022441d92160112209c60700890fce871804487e3184c02243d78f5a01120edc1db00890f168b580448777212c02243b38de601121d8d20f00890a7614e804485330a640224381935601121b7c79f00890426084804486db1d0c022435998da0112017c02f00890cbe4918044863f3dd40224313a40e0112101c20300890c064a3804485a7252402242a59412011213fd197008909e682a804484e727bc022426f93e20112134cf4d0089097e215804484bb2a2c022424591620112115c9510089089e6df80448447492c022421dabde011210dd0c50089086673f8044840b4ca402241fba65601120fbd271008907ce8f8804483bf26c402241d9a14601120e8d057008907164528044836b107402241b19f6201120d5c5590089069629b80448327156c022418b892201120c0c48d0089057e2b98044825f15c402240f98ade0112079c53d0089034e29d8044816714e402240b188fe0ecc786406ba1be23241124069924a0112024d2210089008e11082271f06268200cc0450046068c0d0806900d602c44f78339016650fc0698fc5095a0694a7f818b206e00640d58121009222c200cc04500460684034806b016227bc19c80b3287e16442ac80190a7a46ba069c0450b22156400c83390a7a347c99440b38c4228bc39d80d281630114035855900d2006401181a30342062c19c80b3265202c425784fb01e601140d2865325223f2c249935881e7011419c93290162156429e8591235d02ce02285591f8a088a035c04500d227bc01181a50342059419c806b01e633540da81b1036604dc39f820519760b4c11580b3013223a2079c045004601a40d08137003206940d181650672075c05880f301ee28ec17d81b90436261c52581d881e7068409b81a503664cfc32984b104ba428407d40d393fa27d2035c045003227bc0d281a30342062c19c81d70eba1d8c31086df11920c4c10d93c5130e18ec041890280d3011401181a503420ce429e806b01a603cc097876303a616440348a3d19aa01c42b781b503661332034c045004606940d080d300d603cc09787630b22074c034829d02ca0ce405b80f90366525a097c045067214f42ad86591c8d03e602281a30162068409b81a5067214f407b81b103721de499f81d926f2043c09740f3808a008c0d080d3026e01ac0d280690346059419c80f3016210a44fe827f2142454a07bd0a1206503ce022851d00460694034829d0672075c66a8f710b7e06d40d9862f0cde10940e881ee81a701140358023034a01a414e81a303160ce40eb873b01ee034c7b885bf0cd647b2069c18b0046068c06980f703420ce40eb80b701e62564214933f03624bcc1868d091f8a4f5207bc0450ab20ce429e851f27a61f24058932881a701142ac81a303160ce429e81b319aa4cfc0d584af0852147a035c04500460694034829d034606840c583390a7a01ac2ac80f901ee06dc0dd81b30f0a4cfc0d585bb01a503e602285590a7a4e347e287c9253a147a07bc06900d603cc24b80450046068c29e862501ee057c05880f9021e4ad20afc33919aa06c43c340f9808a189413585590046069414e81a303420ce429e80b1095e13fc7e2877f12ce06c499f8429032503de02285590046068419c83d9151607cc13440f3808a01a401181650672) (ReplayFast.packedGroup 6 0x89c10586c303fe3f8c13b86c5096e064c13f8167065a08040978895108213b48f2420b844e02640c5807b041612dc0da8166896f30a40508b5e841702646a18da1041636540dd81b31f96367c0ff8d99216a0f0c6cb439583de0e542664499835603fa0c1c58b129e060a006c1ab0019106e42a917087ab02045c1439b8d160b8c9ca436fa60231221afc0990326057c7f9917f02ca064c15285fd03260a940b2811f015a07141c0825f0a46159c725435984e6035a16bc2d705c62fba0a0cb6705c62332056c0990c3e02b40c9801d06de0d641f9814105a34e2c46e9372859b0ca44b940ad815a0b341778141289216ec26442cd859a02640348619015a187c04c82f108810b36056861f05e254543c3874728920264166861508810b3630f80991fe616d438441d383564e5a0a8c0711f7201bc16640ad815a18ec0a040ad873602b4248809900d216d429080f303a62ac424c801306be0b440a88103160e2cd459b82d713750b469e18b0082a3026405685b50a421264009839b092203cc558806903a60d7c0a887fb0fe2187c1688b0d165a0b5c1fd841b06ee052c03a81ee85a3026405685b50a421264009839b092203cc558806903a60d7c0a887f728221b94a2482d1161e2c1c582855707f620ec25b841a85a30b3c04c80ad00d212641cd83d5166e0b4417b8af486bf2a5c5518aa1152a0d1418e82d71d060d720e9c01309e601340a092f115262a8454a8a9d0c760c8c32840ad873602b42aa81d306be2ab231ec165155902b62aa81d30132187c31e801307362afc0a087b30c7619ec0568ac08c7b0b3c22045559ac61b9424c839b0026193c32980ff0aaa2afc18e863c8ca72ab40098165028218ec5489411157d193e1cd8ac089330e6c560849902ca0e6c04c80f302be2ab400985b501fe2afc18e854b0c7b2aac39a863c893312641cd801302ce28942c344998932078231ec2d70fb51266248861502ce0d7e264835f06c253e21cdc0990c9e0e6c24c82f901320e8a1cdc6530c9e0e6c30f80990c7a34b41038141086e25dc3d9861f01321d943548c4b1d1636f432c91870d46230c1e88dd701ce3c0232ccdcb01ce3ba21cdc61f0132193c329863d1a5a074c228865909e618249c5839b261e059a32cc64f0ca618f40e9861f0132004c0a087b3138e19dc50580190dbe17c40b3463d8c3e02646b186590cba4e2c31e95cb138e1bf231ec01301fe02640a084370f66197c490874d01ce376c31e8dca8cbf2b4c1ee88a68cbb026430446598c3e026430493728ca704dc30f80990b6a194c1de939307da18340e84653813216d430f85731fe5193e30f80990c9e196432e86530999197604c845100260f7402480ff026e035c45346598c3e02641f686538ca617a43d946538c3e0264906464f8c3e026432787452419193e84e87b285bf36a416f8d4a8c9716444c2904d061228e2309c1ff0c2518e636281b5155913de27b8c028c533bdc2a0c5411dbd032660d80c917690f266e78dcb0792352a313c4a9126d184e5268aa48bb338e4a3184f784662f0226dc75d0bce1d641a98bfe86d71d742f387590dbe0b0a113c18b03c2089a13dc5d904f603a6309860709ee0dac55980e917f2306c61984750142201c91687fb186a222c10d84df0dca3aec61640e99566306c27b85330c262fe41b584f708b630cc14580690c4e30d48118bcf05c203a426d4627986630b439387a120a642045e7436b8c2613dc3d0860708b6004c313845106d6306c61a84750142187c27981410f66271c5e7863b282224e4372828b1ac651240d280692b160bbca95909c8c4f0134582461386b60dae1b5816689ef0dac5a8419f833e13da1b5c36b01e6116c2da436b82ca2fe4303836b011e2acc3098c3503e6187611c8b9c8c270c7410a8c3286d7023c2aa860700262acc60d8c3508ea14c411c8b9d0c2621144238f431e8e48c49f2872506d5184e18e834502aa08cc9f38bcf176e3d4c5f2460f838a059a29dc4610a762ac2303c60708c230c4303846108f62aca303cc23156211bc60d446188c2118c55d46038c421102254c4a90dae121a300c4a10206201c2979176879f0f3c1e68d8e87a735e41e98ee08bff06ec43b82248bfb21fc14545db8d12311a2ecc27b1a3611d459745d788ce120455945cd8bbe42ca2e4c165023d171e0268a908b7f4b3c55b45b98cfe1a0c5b6419b8d16066c70d45af8b5e2cfa2dac1ab02bd16ce74a813704b2498a2d8d5e9259602fa2d7ca9f00ae2cf22d6ca9f0e4e2a8a2d5c1930f21166685686d08b0f2b0455f8057152105c60b884b28af70de459344c581e602cc88643939fa206ac2bd8425000e00147ea89790afe0e4c262841c8b0b02cc20f882e8ac71d9c2b1457b92c240221dbc3b7076a15fc395457990723bd22b9c2f90f0d15c614c869c8adf155c4f2437fa9c63d441bf4305860a33ec16d8cd88adb04dc89082fa86ff538c1bf82c88a2b14545bb456b894e56ba2b2cf0b1b1a0f2477b45638daa0a7a2adce051c160f0470645599b9e371c1e08dca827b38b46bb813d1cc11546a5095388a9b10444e945498aa215242a645518a923cba2a6c6b31e65152635c86af1e61049606981248a8f3fe425242579f96095a29ec5df02b50a660178299231d14560958b5489271c8c676448d8c1a0e5a22ecdad1b62))))) (q (q (q (ReplayFast.packedGroup 6 0x536004816728060cf425988830409051605495e500120514af4822b0436445c13d90e108221d341374145802602a407f814504be05340098493026e1b8c739414d801202a4af2834d05da53c418482c5037615920a2c0092bca1d940a281b50eba0bb40068f0b1a7a035c70c8ef71e4e083496e4145801205942db86c1085606940af81930e32189c3ae8bff129a0df487a40a9801216640048f0b1dee0f1c790408d8012057c0fd81a5072a0a6c84880888027002461980ad0026053404680a92bca1662054cc3300260534046810f0c4200242668145034a062c1c7816705f21102046c0ad001206ac034801d09220a6c13d808d030602641ca9109236615fc3c0894a813300247ee83b922e61542046c0ad00120262009cc330026002404680f302be126461980ad001213740548c3302b2137405681872bca47943bf84cf2122467c4e94187801202340798203015a061c13d8f0a8317002422880ad28ba12320c3c00902b202b4354838f0722061c43b808320621884301886500960bc43718e671cc639b40718488830f0024056856482b31374056810f076e18840a2c009015a133401e848a821f02b400480a9897602663108088811b059c0b28b5080872fe461b82e3077e0c7461a40378a0e047a006c30f18ed00260c58099015200240b2800d008601ec01b8877139e0b943618f9d044d00de1a7803703ae0cb412b8a4b04d500de05f8036808702a4004816504e6062c1e18586801b0024054816503161b1c04c92cd011a09cc0fb858700f60034021408d9742416405f40439f3a00de0f08d4a801300dc00480a90132010c00580991f9621a2021c09902fd00de01b8047008500de0c58099006e3f4400491170949010e01b80090a9900de0c58099006e1094021818b013200dc2128167001209e44bd83930a8e129c11182a104ba421c2569072806f03e40b380f30132062c054815921a2402479c9461094e043c28f857f0f6a255c40d800f03ba47f415e8dfc80130024006c0990152062c96685fe80130514054809910ee1494139818b0d52002401e83a5072e020c39f85c10b06068c03086db1e5a21ec446863710ce1682004c1450152026443b852504e6062c42080090e7e003404181a300c245b401b88d129c6239c0de842301ba184a01bc75d0af218dc2a28ae90321003604c814500121cfc05488770a4a210413980370076104421180dd0c261b0c8b69297036e1d744548796801302a404c88770a4a21045898273030e020c86580090846003406e81a1201a2a948b681eb0119061e04c83830356149458982730316068c030916d044a07f4a1684c30a021a441bf8575148e411c33c8242828b059c04c8621015221dc292818b028a061c77b839f0a820e94047418797f21874559414581e6075c00c833905ee062479f9323030d02a60c5809901ae07fc079814503324eb419c8209030e0014032806300c202a431082771fc642d452583a5072e071c3658635011e15fc17886a71bda08b437140a9841206649d681f3013202a403d81ff09ee082c11982e3176e2f0c18e818d0bb22f1414582150706023a105c099031608240ff80f303324eb419c818700c601940a280d717f22ec47058dfb073e1b1404783a5108108260a28099041602a20ccc16503fd05160ff81650132051434580a9031601ec0ff93ad272a0e6c0f9823309962edc18e818d280238e410a819926b616fc99a80fd094e12e20c6c099067203cc0c58d8d030e01941048ef7074a0e7c0c64145815207fc04c827f02ca05149ca8233176d09fe04c818b03fe02a40648013099614c413f94010026132c079862102ca4eb49ca833904660c7471c8187176e018c9db8bad05ba221ca7288ce828b00741f88269031a04dc2b08144845b00741f887b7031902a60ff863d15662a9c0c58ab106860d7456091e3045a24144868aa51e8e1f440f98155157e2aa4298831d015226949f2435d954e0d0c1ad818b15622acc1fd81ff0132116c22a8abd05c6115c55f8531063a518c1ae828b108e21c47a38f9327ca2aa4372936d022e29f222bc1f32759115600e83f104d2063409b8471028909de310884083ff059c0c5827715622acc1fd8a9103fe116c1e184cb01361e9420ad50f15490f0e0c58ab1152214cc55983fb08b607cc0fb81e1138a564213bc277013209fe03d8d8c84ef07fc22b818b0192028404c89cf1bb908060f08ddc83ff09fc06b82771b3a09fc13b81ff073a035c0c58201176a02845a242018316116c10083c30142306c346888108a90f0e5a78a7b16a109fe0ff80d7031602640b38aa7152209fc0f081f3157e161c04d901f065d09fe04c8fcb031636743a78dfa83ff062c04c83c31fc6105413f8167012e062c0f081f303fe161c36181b4874b0e0c4b2427f882a025c1e1818b013209fc01e8397074a078220ac3c301ae12dc1bb818b08b62ac4097816715662a441fd8533082a21e44008d9d233a16c455f44b781ae09dc6ce43c381ae026425b807b10820f0c6aa44b781ae02640b384b710821b1c0fb44b7831602640b3884106b618e42c343c38132062c4e780d70d8e07040ff8da50316078213fc099041509de04c818b139e082e03d80d71aa908061138099031601ec10586c50d8607fc7f182011a86367c6cb869f07863662100c0990316) (ReplayFast.packedGroup 6 0x5c4111959b210e00e2048c1c30121016e178805a812300e48b9817e8043020403f80208113129c03d85fb070614d46c24085a29e07e2041c0d91f0a0d4c3e940638ad6131a02ec5dd00ba052202fc945079e0f4a02dc1370071016627c90c6808b39d402a8ef700b600e402983e91dbe01141a380130c0e101c236821d0326173479381c10baa098c74640458072014c1f480450c46181a029c05509ca00e41f680531e42017c3188059007201549c980531e42017c77b8e7500b60fb427284e102563cb403181b31d1a169484c88bb1e4d018e7628f210d7a173c01c8e751d52071c864819d0b8a1a8c22381d11186035c793815f07a2087c0c9876506d5017e02a8ef70b9e39d402d8039036e06f47548e8d21ae230c351885d210604ac1d440598e7e07fc26780d480a7015401c83ed1cea3c8470c8053068e3bdc00985cf0c0e101c048848501be1adc6ee84371e49015601c83e107c60f740258055007239d469688c91a6a1e1c164836e80ab00e41ee83e307c23c2c76f80551e41012e01c83e10b6a03cc0698413032201a41d683dd07c6012c3b28f211e163b7c30386a906be016476286310eda047c01f8f2b050a377429194ff081a4f64a78814080b30f7476f83e11e160f8c02ac1b71d52095c2218ddd29463862025c03907c63c8401c83e10b6a03cc0c8806907ba3c2c76f86070d520f444628855100a3af46ee80bf007e078c31892f7037a3a3201dc6071e1500e6018802b001e07d473a8039037a06dc314869f00ca432c7908ddd1d1a461440186a31e4e3aa402c9096807300c4015800f03ea18c401c88610c5100c60fa81c30c6207d40e080390056218487981bb0056003c0fa8ef71dbe3a347548e191b9a29840f181e71e4a082c6ee402b801e07d401581c1037600c445c806500be00ec45c805f00ca3bac7698e871d4238446e681e303ce055c6ea403b80763b3c74c8e070bba1124067403b87823bda018c1f50056070c0078e750b2a0ee4018813f1c660f04717403189fa3ad2015c1f5001e022403280831172432c01d802b0b2a44040db85ca8057003c0fa808900ca432c01583cd1b92440436886bd031900ae00781f5011201948658ddf22023cc436886b50319003e01881f5007a43cc0078f0b00563862018c1f5007a43cc814800f068e004a016c0291ded00ae07185391565003e0fa90b5007a39d48148083001e018c097802b074a3f8c1cb869b025617047928ef71d523a3483f8f2b101e20140c280311bba430471f402b83ea00f4041806321e640a485a8407085e09bc01584dd09ce08641cc859d1e4a3bdc70c8ea91e42377474685cf010a06140f6802d10061a8c42e8055075500ae09780f903ea00f40418063009643cc81490b51cea1a6c70c842f025604a477b8ea91bba41fc2708173010a203c79687bd023200ac71f426f81f207d40e181710c6107d60fa82678aca20b4133887d1b1907d60fa800b1cea274c8688047001600246c68f2b1e420f2c03d8ef715764b4479286ab1e4e25bc24b90ad1d52161426e85631e5907d6004826f073a05fc4e993fd21a2011cacd84e703fe08b4796877b03e909be77b95e509ba002405487651cea4ff43bd877d1e5a3cac36a8fcb053e3aa2133cfdd2bca0014034959a84c745c442f83a684af1af4073840c8487430c7dd422d89c239d2115d1d91d75089e037906c841b1b5c00491e721c21b22105c43111cd08260958bdf0bb608fc238415782ae452a101c4ab096107ae36b81d883630024044402980120e740f581b103d2023c39f80ff156e273c0f9833112621254a78813708ba00a425e41eb83620e7400480cb03d616dcade839d00120f240f4808f01fe2adc0f9893083ff1cfc10d80fe83d70e7400484cc836306c40f4c39f002507763938b1505fa04fc8dd4191830206420d8c73f2bd203fa0d1c74d111a112477a81998d161c9c8784191816616d2022c0451e8906360738aba8317002436841878b7a2962065c3ef019505bea9c80e705bd053617985c881ab059408f92e7131203520a2c263002504f6310813d034a062c087413d92ca022416582670f0247743bf41238bce1ebc004875f26fe522c36b812321fa3c92091c16f021219ca08ec5bb0f55046620f851f04da4962074c1f50a7a00ba054c5e302b502662c8955680872dac2dc85f316d101063838f26805311d46ea40138012010c014835f186e02a4020802900260e140b395e905162d449168c3480830024020804381e605942da873f00860264014835f186d010e0b2802906be004ca018042808300a402080c3801202cc0fd81190b6a146c0d895c1254e188c1f6820f0da101065a880410153002404cc0e91e150106014835f00122cbc68d80a10c460e041f681ef0da218ec1078421278634da014c013005206ac0fd800900d20a6c0af80f308421d9402080a9072a178c7ee9173013241f426294a12b7e04f42bd8ab081531d9403291b305a901060d5815f1fe603cc034845109ca012404480cb206243dc3bb81c30382273c843828f0e821564a878041166500a600480a92bca051401a80cb038607040dd80290a0621dc2ad811d02ca048c4e785590186037456481e8823b004c17082e30eca0c145828cc10736047494b8a0b0dae27da0a2c0a9028a053439f800900263fcc0af81930085)) (q (ReplayFast.packedGroup 6 0x1844953806b00de208c02c866d0a110166303953880a716ec0d5851b0a3207bc9b9833f00fe162495482e9050209d409b827901f651fc3fa80950ce5001607c8011001e188c00292932806196c0e993d70bd21b42002c011001e014c31180f90356064c28989c70da2016426681ef00e2449c49085e90c1a4b1c9bc80050d4e074c23581fd286255fa02cc0f90c461b440d5820f038d014e31180f9001e01140d58519026e1bdc15c82e90cf203444aa81a90da24114266915104621d441144011802203e4922950301f206ac09b82b90dee003c02282e90cf2014c6ab81c30162255462b4053808a19e401dcb331e55004600881810a26146c21f8439001e42844e980319e1615a4029401181f2540c01d400f802203e401886230da60044007803100fe188c07c81ab0a26146496080592252521c0b381ab2252144c368806512f6058c19c905e80cb06ac09b82ab056205740f3813501090166008800f00fe146c0b3805913261fd42604059801e00c4008862301f2014c0078031002203e402281ab0e7e059c03f86230356064c36891270e9a1d7415985e700c900c60b3851b0a32004407c89a30075004607c800f035642440e1903b038d003e07c800f03de016400883850071004601d800f03de0e541c584cd00e2004402c804503561b4449085e900621a4450586d3195203b432586768063064c9064011801e01140d581930a36144c28c875d056603e426681ef048647942f68011000a0e1486a848700620ba408d86d100cb064c0d587590b2204fc3694031832606ac02284cd0bda1d642c890d51896160c47b816721424a4c3378ad30d5a2aea007c0f900b206ac39f803108fa03d40d5803108fa032c02c80650c46003a032c0450b6e3e2c1c2803a806317d4167804503561cfc0c985130a3201943ae858321c20adc268803111ee3e2c11283850c0e38346fc84d921e22b6471c89b280630164311803080cb016402281ab0e7e01942b682fb0372020c039860b0c4607a41da8ef680e7011485d807281070114289851909a24984269407383561cfc3a6816700e6181c3fa936c80cb06ac39f804500b2020c289851901aa02a42f190bb1f721344269828108b232a4917860700ca383206ac1930e9a032c30383850cca222429e891500f63ddc2c640838356064c009860b0c4632a41da81a280cb064c06a405981f206ac20886f700b204dc15882ab0572033403282b5008a032c88b85b703561cfc0c986230c0e020c706822501ab066478b4065835604dc15882ab0572016403280cd8356178c0a8406582fa03e41334059835601640668385233e019202cc0cd0356146402c848720da01bc03240cd8356144c28c84d3044e09aa02cc05900cb03e42664059835610442e0839708660f6478586d10c0d0116022805900ca033409480f900b64be406a40cd80ca01140d580cd212242e41f08d2d0f0d03360328059008a3ff43c49033099e03e40f7406580b201140d5851b0a2614642f183b92bca0f6c7dc80ad07be1344037877d01ee0fdc810860680b301140d58059017a01942f183b90efa0f6c7dc806f02a5019602280590a36144c0668243077a1de403293fc819b01143c380cd025301540d581d0819b1e1c0d581d101f207bc3c3805903561cfc0ac804500e2064c06a89d31e164284140921b1fda4bfc3df8e191d523c9c6ee8ad3019902f60d5805b04a1016602281ab00b257940ce4059808a02f40d5873f02b203e402c85e307b63ee403781290a36144c21d803a82a706ac39f815901f2146c28980f707ee10ec3034059808a02f407c81ab0e7e146c28987890efe07bc02c82431896004473a89d31fda04ac85082eb15a62aaa05ec0f9035642441dc90b902a5011607c80bd038e02f40d5873f008a03d677b822d1e59011605e877b008a4ff205ec16701f202f40de81ab0c4a10441f6818d01ea572a0c6c0bd037a06ac312813705e21e2207ac1ab031a02f40de862507da0e1c40980f5026e02b417881ab22521e1c5c282bf0e8e27a40f687210caa49120f6d38d066a293c284418d817a06f40d58137082207b40c68625099906360c0818d2b961dfc15c878883db02f40de80f907dd079e0d5845e837b06ac208903b037a03e406541bdab36213c0ce40bd81f206f494c81ab026e104428c80ad03ce44a4409862505e2521c258801701ea181c1f3838b0f0e0afc4f480bd067219d40788f10817b08149de80bc83cf06ac09b873d25321464987851303ce135407c83f5124e4f520f3c1ab026e0bc4312848e83a30bc409b41c7899a014c78541bd835606de81d8266833b016c3c4418d87ca3fe20c2c32b202d05c609b898f156d055e0048d4c82933f6428f413581e61bdc208813520da0ad4110801702c6075c05e41418012142a09fc84d23ce047494992b925ad04be0798583147904a685089d28233016c7fc89630f1101160228f0a822b0e1406140e38012417c360811481ab016c056803a819f22d456e8235160d016e02d80cf01aa037e314893300710356067805b0949033e067919f0071033e0d582f9074206ac004849703060bc417b82f900b6033c1c191b322121dfc2bf8721261600e400488bf0a4a1422067c05b0012125c005c1ab0166057c01c800b09de45ea048c4970729016e02d81ab05f20bc43be83a10122) (q (ReplayFast.packedGroup 6 0x2b414980d904ca06bc23683bd039650340238789053a40fc54185488087001401d804d00a611b40b285c7019201143c380ad0526036405080431e4d014e00280450f0e013401d846d015a00dc0b2829327e6232c06c8e150b1a010c42880a11b3901363188047808a1e1c3c4803702ca047c143898920b50116312803b82ca00eca5080371f8a00e201dc037007252649ea4037800a00dc3a487871f2e1c1400280370e921e1c7cb894d0c361e0ca6f87210306349201bc00500760044002803b069a011401b8009076202b41f98621027a44743eb88e907fd01160b2950f017d00dea878165008a00dc33a81e101e2376201bc16528be00da022c63100770114026804707d63e5c9e582c100750136002804708da0fcc02280611f2e18949e58fbb27ad011e81d8045a7aa05944a6837c8077543c4a694e08037362ca7d401188da00e2002c01b000a06ac008843501fd006e0d58011185a01140d58011011e03fc01d8507055e047c1aa813700362adc28a8b8d08de03e470f40458356004407f803b0a0e0abc0ff86e518722f4c6938be8807706ac0088193042d006e0d58011000a03fc1988193007653c410b40118356004401d801b026e019473a401b803600440228005002600240d581932a1e0bb4a78894d001a0c24023862307021b444e390eb10322642022c005007601aca788309129a0bb41a680090356064c0b28045009a43d4163911d119217bc9068623037600a4455404d800a0cc40d585130a32104489c8fb711590116002800902ca00ec03594f10662253417681ab0326146402280531a0a0df433c86e109620134906406b8356064c027c07920e90136022800502ca00ec0d581930c46579401490d11dfe38c427587270b5a04044a68af0808b00ec00481ab03260114870820d023a1b4201dc005001206ac0c98c9d0226043c310857328761e542a14011800a14640088abb01f205940278ab3152200ec026806b0516517ca3a838520362afa035c04f002200140b28a91157603e4559803b003619fc64a8aab05de4f2ca8786e519ca2a92027c0110036013c55e81ab03261c9c1b9404f80222aec1b2801a802303e47858011000a0594035804708de181c0028b5900e20a2c0278c590436141c37289f917ad013e2978005020612842a58329009e50641158bd70fee1b9417a889105521e0c2228d0a80e32d64002851b0a32517c169816928ea316431d8bd716ea1b944b9406b8c0e00440028165186212045a8806b28be215c61a406b800a05945a8828b020601ac5e78507186a1aec373406b800a244c4fc8c3500b31b9410d401180223c2c618801b0356064c61987270d6a0dca008c1ab03260044035875d1e16011c62b8607000a25345eb800502ca146c28c8b591652414c1458c59290e0164260406b8022006c62b802b8e4e3cb2008c00502ca006c237867f0356064c0158f1703561c9c39a8bef16b600445ec810100e201ac208871d1c6901ae0d58e690e9a01ac70f40718356049c3a68f051c6a01ae22c912680cb06ac0c98ae920e901160d581930175006e0d58193189a006c0c9804518b501669859104808b006c02c8045008e00140c9816516be01940618115093a0ddc1458bab013e1802032c19301f2006c02c80451852118c785404781f211a40d5807b008e42446c040598326004c699404788d20842022c193158100ee23380bd0421006e0c98ac1032630dc07c846f1e1500464a68005800a01140d5873f032600446038c5f15820b8c00d80470076316c0c9823f158100ee1a981ab0326002401d81a10d2a014c2c1836b21aa104437b900d03fa06b481d91290c4648740cb405383420d4c0d59281058a1bdc3ee40478326317c0d581370eba2fcc095900a8037064c06b90f11c0100460b3801103561cfc00d8aad068a0b8c14186e5252623d455f401b8022001400d803185c63b1200dc01b0026002400881ab0e7e00c423484630c462fdc7b09403172e301411783271762077414b828a806306ac39f801100121c9c002804503263c5c3ae80310076035c9ca85051c1d00ee0d592971a7a1bdc18840318e4e002478b867b120e004c00487270356064c3ae91e709b62ffc36b86df03420b0c09387c50c46419200dc1ab0e7e0044393804500362fe4600867f09d100ae47b8f12803700440d5873f003608fc47a8c58803700440d5873f068a4a4c3728cfc8023011455e8c03002208fc62b4011808a00146018abd02ce03e41a281ab0a9600ac62e8011063a08cc3118bc10c120e0436893730c7616f433d8a0b0f52520c48282d705ba3d1c1a981a104b62f640f2840f20c2006a015c04518062af40f98239174d00160b3800501f200460d581b70055003e226906c800b064c002804500a603e4008800f035600c48a8807125fe00ec1748679008e1bdc15882ab057208940668064808f06ac02a92a7085a274a01dc1ab0e7e04dc1048e748063064c022800f03561cfc9bc803105d209e409b80fd026239d2018c045001e4de402c851305f601ac0b1804720c6048401887bf2b7200ea035c30b06723e4469e850880cb25540cd4059a3d609e433c405380a64a4c07c8011001e01140d5873f0a3615dc9bc838912f60a0441190bf20c64aa47dc80f480a74a4c00280f90022003c02281ab0326454497f80530772) (ReplayFast.packedGroup 6 0x4cfc04b80ab0c76195c022805908b610a4559851f07f6155c24f883c802b002455d84a10632022c2d1843d155600545544059800a00240c4836724a2149c86094b114ad01160058ab106f23b7a008c0110089015e0048298802300441de806f21fe00ba025d0310071011606f84a4806b0e140c0947724a2250c2574011800a0042005c009006a2aec005804184762a9201ecab315520c5c4674035807a002401a800a807b002c1ad802902cd00ee002846c806f002401ac40b157500a600c80b706cd005609386448017002c5568009006a00a41a6800d15760014004846d002900d60068abd006a2adc5608727001a002455d836506e500d60048abb158200340c885fb1e42056c2f0853d198e0102005c00b155a00a45608035032205c201ac009000a00340748abb0bf6097c059815f006a00e41de949909e245ec1354035956e04dc2388e6c8053003455e40158bf60c1c790400b955a003455e800d0f4200d40b28037001600a498580151549002e0049087094e00f48188535001600ea01ec181018500ee00484a7206214d42524037801a1e840168034805300dc54a802915f900de559828b0ade2afa016c191007100a69168b00802b00240068abb15222af45598aab0e96155c1a482db0e522afc02c9254801f0d9c00c4009800a00b40078989007a005432e8623012a0e04014835f006e00240b383a304f204dc214812f13ed003e002802d002a0e0401482a50c460d7c01b8009001e011445f8167210e04dc0c884df0b6a4fcc0a086790076113427c8fc712aa17c42d78b670352374c6d14045801e059c01681a1002a0e0431182ed2a1e2642007c005007a00b400a838100520a943118037001203cc00780190b6a19e409b84110dee0684abf81fd0272072483d820500c218143a8845e807b00140168029002a0a94077803d008a068474f403d800a00a40778015054a429c016865d0c46062c1c0800906ce067c01e82e9026e06442da80e301e64b9a01ec005005203bc00a82a50c4600f406092e7031d00f60028015054a00a48538623001203cc2da91292b8e00f40e7400f800a002400a80f30b6a00a4152862303e6500c2bb833d08be003c102402d800a002401680f302bd00b60b380150c460d7c0048381005a16d401d83ad017500b600280150702188c0c5805700520a9401b813708220bb44a6950f29e244e433c89910b2e0c24160806d0bd618144df804b005a001401481372a1e0bb400a8623070225344c882c129e20a9401b80570cf2062c2f5806d061218144df859711820d7c00489770b5d015e014801509be059c19894f1026d012e0028015054a188c01b8b6706ea254a022c0150c460f54090403d802a188c0e6816104fa0bcc89a402d800a00541528623006e37946ef876b0ece37144778de280530014016800902be00a400a86230702062c01d81870bd24dca01dc0150c4600241f6939300d500b6002858b0012057c00a80290c4603241c04029800a002400a845109fe00a436f84e5075a137c0c8862306be0e0405d92d70be20e82014c029002a002427283ad0322137c311859b0702062c050804b01c500a600a86230129005600281fb0076059400a80bf2a1e54cc886813300710056004802912ee002401d801500d200dc01688e9065e00d4176834d0b66447a01ac4eb015100b6004801500d200b2014c009007600540328069005205941ac804510ee00f42c34015802a017c43b8157002b019401d8165006a2cd454e80570136005459b405f801225da01ec07b1af6039c6a340358196017c01e8009006a0512065c03d0c164424004826680bf12d401e8ff9000a07ea01ec4b500be032c4b2803d24320eea065c05f036244242f4818a80bf12d402f917d01963f2c0e4403b8076059a02fc00900bd032e00484a28193069416840c3869604da05ec0d30dfd02ee004920c8163060442b40ad8b2215c2054c00d20e902860048142813f00340f540958012271a046c0d3148d02160d292c0810700340ec4079801204ea009c013186101ce0478b5480e3034c538406b834a237200ac00506be407c00a86170119019600280090761018e0d284d080b70b7413840538aa61f32026c00d0765011e5568345158100de00281fb006d01160048e7912421b42021d03b007100ee00280f30012057a01bc005001202b402d83f30c4200e408c878721ba18a2011c0dd10dd006e1118245071a0f6438e8062801b0be40028165006e003400d8137210e008c2369499000a0fcc0d293d504da44dc38e4023800a00341f98009006e006c09b8023092d006e002800d07e600e400d84e707c24ff200dc01b001a517c01b80ff01ae39d423885611c31006e00d800d0d3206d200dc03700361efc45f95790072001448f800d006e3e5c31293cb13121b5ca70828d19dd006e002800d034a00dc01d8f972796006c36b895b0f564f449ed403b8072001400683f30012069401b8137094e00ec1c1801b12760dc201dc005001a00dc09b83f3004711dc28e83e727a9003601b803b015a01143c38b85009a010c1a78989001a28346448293117e16040114043800a01143c3804d006e00ec2cf846d015a0594029813727e6171c3a280c90086011c03280d3066224aa032c265099619d45914047800a01143c3804d006e00ec02981370e8a)))) (q (q (ReplayFast.packedGroup 6 0xa60088165180600cc01480010022059411e8b96806705940168031801200046038bb10d02035c9ca9404805b09a400e802b826e02bc73a401182ce00040068409000200346198011038a4c2c1b68c5f184a29ec5e04011800200140068c3308de317429b802d04be404401585e701ae1a2c0088e10805b0024006802d0002003462f8c5d0a6e0cb4619846f16b63dfc48287e3296e2fbc4a68bd92a4204041458529016218ec03d8f9d012e153c075402d81ae03640cd4011801206040ad80108057247c05a8009123e076c196825f0f7e391c83886df28a600b404140258dbe5602005c00917f230146038c0100162fda011c00901e1002e000867f0aae0fec0118d3e80030004556800b02ca00943d08587152200ac004800b15622aec55980a5082900ae0068abd04361b940128aab06921ca416d8ab30aae4952012cac1001200940158165038a002c0188aa5106a19d405f800b156249a454d4031801200940158165038a0d440058ab115760cb45968a9b1fbe23f43e78363299a0bcc5754025806200140048037005640440b2825f038a002c0128ab1157601043728099234a1b5cac192e9040e00cc55f8a910c860b32019c00900162ac41fd853b00022aec5798a930c86504401982411d1d01060b281c5008203f455f800900162ac455d85a915210106004800b15622aec55f86430a62113c92d88fb10ea31141bb84d6806f00ac0b281c5004a22bc018c02b06560d441b182f3005500be00480e91e4100ae0008aac804b00040068b0f04d200aa000c35b004a0004470802f051500060008abc805f2acc017835b008e2b04004802500022aeca52890d0fa2055455e8507155100be559802f0c1e0092017c02500022af4283802525261b940058ab107f614ac00e8ab70aa620fc0828aa8805700740b84025957e002455d800b1562399447f87d1063a08ec9f38aa5006e10f200acf5300310006004802b004a00040058abb06b62ac411d8aa5005e1e2c00a8afd019e2cdc7a9834515da00645298a9c805f002455d823b154a00ac01282e306b60114018802f008e518a018c0091576002c5588025008a399447f87d1063a00ac00082e314a22c0a015c0011556002455d802b04762a9411a8aa700160432017c00900162aec08680ce80570024012800115761e2c00a8afd03be0102012c009157608ec01780251e4200240298aba804b002455d800b0eca2a94017802b004a00c4359805f000a0024392863b034a057c7938373216e1ebc084810d0245017e00489551e4e02b42dd862d0b3500c6790802f801200ac25a8abb0eca056c01881bf00ba01e47468edf0476091a015c58b0afe162401585e300ba00bc01881c30abe06fc0bf88bd0c2500be1718ec50012002c8b2913f005617942ef85e30bc2009455b876506b6408c0178f2d01ea0becaa08727118237ec572405d800a0fca015c00900162aec015913f1e42014e35c8f24809f3c6479b87671e4500ae2c4857f05c61d941ad802b204611e43d8402b801200943b2804f00561c9447b80090b1215fc0058abb1e420dcc2c686ab2a8219cc792402b804a2adc0158ac0809f009455b8765009d009600280010016129c012803d09f61d5c555403d80120eb42f183830121009601e80250012000455d800b05c62c0438688fb10ea2ac42988643062a1d941ad8afb188a0ddc28e824524c23b1a012c0050012002c01e8315094e069480f851f00122aec02880250b1a550402040258012002c1718abb15623ccc3218835165a2d0446780252389014600486330d3900f61ad8005094e06940b3851f067a49143178a3880030d6c000873f007a0144029829505c6001400480590676129c069876500e2408c241866902ce0bec00c8701130616347644059800a0cec25380d316e62f342c589831b35014e002800900160d6c000873f00a2129c01e80d321b2147c922862f010a19ca028c03d0f1600541454045802a2cd201ec00900162aec5588333157d00960048339034e4d7400c400180122aec11a8009001604ac396834105c62aec558823b008a00f417f8317063a0c6c2c78015105620c4414887111321fcc4718291028e17443f28773004a014435e807d0faa21543ec87e91fd2042c20b8001014d00f6004872d00160d041718abb156200f4286850f07fa4014449889b11223d1c41988e31cca0a8c2c789d90ee617dc12785f9002a05d43d3403d80122aec022872d06820b8c01e86b311d901160048abb001604ac396834105c62ac4320863f0d721dcc47188291122163c59d829102ee093c2ee8815230d00f6095872d1d7e002455d812b0e5a0d0417180450b1e20ac41888291132238c14887e50bee00f402e805311ae021c3e04045801205cc005812b0e5a0b8c55d8ab10606093c12480450522224c4488f471146238c73289d90ee617dc2fc87bb11b21be400ac4b5002901160048249049e0c0c0b9800b02561cb41718abb156217748c3880f11b600f402285fb0bf2017442c85530c5623ec44b88eb1cca3d6c37c89d8808b234c35f403d8012002c5588abb08e6118402e40378016043455540158012005486c8abb157e0f141ab843c802b436455f8ac106b60b8c00a873f00122b0455d8ab3047619fc552803d000a0cf40058577158203cc558852b0eca062401b873306ce) (q (ReplayFast.packedGroup 6 0x407d801317ee00048578b4b000a06940058715094e014c0068c07008200640458bb0801b0164077400ba15e004c5a58001067a00ac000800520461cfc0098c0700ca42bc5a58bc9020e2f7c020801500b50006009800f0016028c001801300ca001401d807b0002175c01c903b001a360a007c00f0076004c001802f00c9003e8578013169601940028037266a0ce40168bb10032391c0eb83572766003c08b9315031228b493e80d080530acc1568092802700cc00190af008a0b8c00281a500520cf4018805f062e004c03d803500de0d1410a935b011e03f4253842700a500d600180a300ad004e00180a3005200c48578045067a0b8c00983c5063e0c4c98282fb0162380a009c003000a00a4018805f062e42bc022833d034a01bc1a29529042a21140478f431f5e129c01a805307f2013c023825d01ce004c033803d018e0b64028806b00da0d4c04982bb14cd013e18080478e4a4f7c0094031a0460012014d0af008a00140188029008e4d3c0664047a15e011402780cc806342bc02280a5008e00c4027c019016d00c600190af008a01c40528047067214c41718005022e00c4036834113d6295437288451092518441487cb0e7e06243a94031800a42bc0228117014a19f40234005800642bc018828b009e0014019804500e201dc19a9015014a094c1a280c5008e391c03740058006028c0278005051600c46028bf700ca038c376852d012a507447c888b01360b3c0568253013a12fc28780e1172e47fc0508f24813b026c0568065009e03f433e80ae8137000c0328031180a00145fb828b0dda038ca0e88fb10ea23e43e5804f215e2d2c19a852d0c924e3c2fd8725013603f410280970c8e2fe204dc003180a1bb4071941d11f621d447c888b17ee019404a833501e614b47ae84bf011e143c24f84190092026c01b800b012e0ebc06c82050aba3f12027c0a3000600141458031215e19e410980bd180a2d2c5e480e30a5a0b84191810514d6244c32491bb17be023c2fa8725009e00dc00580c9003202749f140058062001414580b5017b00cc038891700bd02d60518003006200141098679051630145e480650a5a0b8420085fb030203a47834005a15e00145a58033008902be06680d2815b000c17192de800b001401d804b80f63632002d29f000a06040254077800601c40328a8f00d900c6145807702ce00c407c9245252618ec37280ad015e02d49b880bd006601b205ec00305c64a4c3728033000601bc39492550aae004a05ac00317ee0194603852b012a2f7c16d87290692053c7d3925501fa23942868666815f028c9498703248a16ec19b9041002a02f448840ad80ee03e405b8bf71762301c045c0b517f101de0188337062602dc032805b805a2ec2018c16700060a2c01882e3015e041437880ad02020d14045814f2a52016c2718369011e211c424807b00ee20943f88d19028e092c093812d01ee1fac295841a820300cc03740af8066017a056c003014600c402bc2e3067a0c7c3d84031814603e40189293248a4aa406d80af1f2a02b402b403180ca00c400c80d281f303e407dd30b00832e5c020806481f34c2c06640d380822e5a033c0d300ce004207bc0030f96222c25f849f0f1e026a078c0030bf63c82017c5fb005d00ae18f802a81df2f344be862f010d033e03d814a805f028c0174025836a097c196891f019e54cc0128e4681bb062414440a38eca000a00ec321003902262018052803b028c8db80dc801b060400e400992020122001c00300660032000c00100120222002c005074103b60b7800081d7001413640e9801214fc00040e78012181a072c00902b5038e004816c81c356cc00040bd801202f206fc0052955024e002809280f701ec00040dd8a2e000206cc0051129035600483d681a30024439404d80120132067c00906f5033600481790001032e00484648193002489f40c7800a267a062c0091941030e6ab800081832ff400040bb801231c205bc0092622000205aca7b000102c60048264815f00248c940ad800a28d2055d5b90001029e5698000814b08e400040a3a6120002050c0092129027600490b68137001427f409588f60002048c0090d41021e0048672810b002433a407d81ca000203bc077000101e6070800080e3002462c406f8012316a036c00917d901ae0048bbe80cb0024600405f80122f5a029c0050a3d011e0048ba4808b00245ac4041847a0002019c23f000100b611b8000805300246114027800a057a008c0050291000e006800300210076000807b007240ec6c64003800200240bc835b02ce0024001826501ae00742329404803b002400e8269004d000e00481e3040e005400c800318b60074013c1370bb639d2001c00917da141c62c8a55108e3d1c43888451f5e3d0c3e8831d0682004c4dc835b27be22dc2ab91c70e4a174c39886850e7e519c145852d03ca4f942d3864d0afa0fec230800308a60e74024849f0a21000e00080c503aa093400080c5018e000c013809d114100460048c56801b00240088029001a315a014c167001200440b28c00802300440b28c03005a00a40208033006101060008009000a2fdc23d802d180e03cc5cb81f1014600dc94c9293248a0a2c37d916513aa14ac28f849f17f20fec2ab883c806f05ac000403382ca00b400c85070015) (ReplayFast.packedGroup 5 0x26240018a752a1e40f2007c0010012086c153803b017e004a005c2f30001002603d80031b1900169fe800380020014004821b001e000c005801503220594153803f00250056005800f0b920002005c00f00020024005832b030a0bcc18683628007000c00780010012086c00a80170426392c0008009002a005c0b2800f0bf9005e051832b030a164c179889f061a16ac00640158002059400780092252005c08f832b002a50f40064017801e0534000400f801200140d2800f0ce2009a007c1a5001e009a00ac2530d9a290a007c005001200041f38063048a12ac0078165129a530a007c1a5001a097c013808307ce1b74031400b800600040b2828b0012086c109887f1c7900260058005001e002436b8001002a006438b8165003a005c0888255137a112c06e8013810a004a00ec4a7034a01fc010801d0112166a00ec3ad0eae04cc27340198146002400a8fad0b8600040058005001e0bcc291819102ca475c0f08dba802b0004005832b00120714046898901963c9a005c005001e0024000800b034a129c00c80810962001400085b502ca1c7406f400f8146002436b80050002005400786b10dc2026438d8165036a00ec04880250046078405f8dd8801f028c002800f0012000404f81c503ee1c4c86a803b0b12543c043401987ce009a00ac0010012253404f401383c2008c6ec400f8002002404f834d002a002e05192a9001d0026051800104be0024006834d0016004c409912904b20bb416281b3032a25a433c40138146002c000825f001200341a6801f01b619e495481f70b76166c12d87a28017000412f8009001a002c00f800500ba06041f0801303ee18ec07a8073185a2f4c00e8c1e802703d407f400b80060014000825f001a204c89484ab04060bb4a4383e907ce039c7f54009800a002412e83e100d100260028013001610841f080090a01002e05180130cf2002c02a85008017028c000832b05160014843940d00c224047e38fc5002e01240b282f301ba3d1405c83e107c6002c87680c1017611fa009c0a300020d340098679002b0cac17383628027028c002800103ee10842dd83e100921b644a6871e801f028c33c80db06620492002c0050706010a006c0a90006028c58889f2800b00040b28001000a0cc4a7894990071001605180030516002c002849b001a0b3c07880e5038252b41478bdb245a2d1a006c005093600040068b4705e63b12006c28b00ea00040819605019e0ca419287ef17b62ea43fc82f3100e025ca4d400b800601149168070800b028c001849b0516000413082e1020a1bc433c8e2903860bb472085fb008a24a403640018026))) (q (ReplayFast.packedGroup 3 0x9a003c2f3000d003e00180c2801700041768009800a000c9ea40078002059443f40058012002c003837d007200040038005001a0714004800b0076013427a802504010016004800b000e0df400082ed0009001e001804b0146000400780090016047c2538069034a064400d80110e3a001c06a8099080a014a008c3010322000425381a500064ff41b08028801f0024005811f094e01a40d28459000600047e284e7060217b400781b521fe00440c884f50155003e051811f29fe3e1c122801b01d61072005c165000100260008165001600040048989001e0a1c01d80d7002a443400980be802b000c05540138002) (q (ReplayFast.packedGroup 2 0x2c45f87bf2af205ea003c0030002002c002800d04be12a404140038516000400480130076000c0038001000a059403c807d1bce2e846d4400380020014001801080270004002800300f600460038d5a801f0044007800b000622fc0534011801e001400180ec801f00040b28011221a412c00740118166) (ReplayFast.packedGroup 1 0x800502ca002c0078003000e147411185c100120054217917927e6139a004c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34144 : (runProg 6 (evenMask 217) (s34144,get4 s34144 0) p34144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h44 h64 h72 h76 h79 h80 h84 h88 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u24 := (R (R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108) u128 128)
  have good : Claims4 f s34144 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1145 u88 88),Z4388,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5264 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u20 20),(R (R Z7121 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3684,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1349,Z4672,Z1349,Z1349⟩,⟨Z2049,Z5476,Z2049,Z2049⟩,⟨Z2796,(R (R Z7521 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z471 12),Z3880,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),(R Z4847 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2239 u108 108),Z5747,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2978,(R (R Z7797 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z883,(R (R Z4198 u15 15) u79 79),Z883,Z883⟩,⟨Z1736,Z5158,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),Z4494,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1953,(R (R Z5280 u15 15) u79 79),Z1953,Z1953⟩,⟨(R u84 Z2672 84),(R (R Z7181 u44 44) u108 108),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z262,Z3737,Z262,Z262⟩,⟨Z1382,(R Z4766 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z5538,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R (R Z7611 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),(R Z3998 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),(R Z4873 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z5804,Z2329,Z2329⟩,⟨Z2997,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4220 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1773,(R (R Z5216 u15 15) u79 79),Z1773,Z1773⟩,⟨(R u49 Z2524 49),Z6897,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4539,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z1975,(R (R Z5296 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2746,Z7280,Z2746,Z2746⟩⟩,⟨⟨(R Z299 u72 72),Z3774,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1406,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1406,Z1406⟩,⟨(R Z2160 u44 44),(R Z5600 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2867,(R (R Z7715 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z573 12),(R Z4034 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1554 29),(R Z4903 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z5870,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3031⟩,⟨⟨(R u84 Z1031 84),(R (R Z4241 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,(R (R Z5232 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6984,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z4602,Z1307,Z1307⟩,⟨Z2033,(R (R Z5312 u15 15) u79 79),Z2033,Z2033⟩,⟨Z2774,(R (R Z7355 u44 44) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u24 Z359 24),Z3857,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u12 Z1429 12),(R Z4823 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2209,Z5666,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,⟨(R u80 Z1644 80),Z5091,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,Z3050⟩,⟨⟨Z1091,Z4330,Z1091,Z1091⟩,⟨Z1851,(R (R Z5248 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1154 24),Z4414,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1930,(R (R Z5268 u15 15) u79 79),Z1930,Z1930⟩,⟨Z2660,Z7137,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,Z4716,Z1354,Z1354⟩,⟨Z2053,Z5496,Z2053,Z2053⟩,⟨Z2804,(R (R Z7547 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨(R u93 Z1485 93),(R Z4855 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R Z5753 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R (R Z7801 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4203 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1751,(R Z5171 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),Z4518,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,(R (R Z5284 u15 15) u79 79),Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7245,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨Z1388,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z5556,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z516 12),(R Z4007 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1510 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),(R Z5819 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3006,(R (R Z7830 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4226 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1789,(R (R Z5220 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6910 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),Z4547,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,(R (R Z5300 u15 15) u79 79),Z1984,Z1984⟩,⟨Z2752,Z7290,Z2752,Z2752⟩⟩,⟨⟨Z310,Z3800,Z310,Z310⟩,⟨Z1410,(R Z4803 u72 72),Z1410,Z1410⟩,⟨Z2172,Z5612,Z2172,Z2172⟩,⟨(R Z2887 u128 128),(R (R Z7729 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4042 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1566 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z6723,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3035⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z4247 u15 15) u79 79),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1825,(R (R Z5236 u15 15) u79 79),Z1825,Z1825⟩,⟨Z2575,(R (R Z7000 u64 64) u128 128),Z2575,Z2575⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z4624 u103 103),Z1327,Z1327⟩,⟨Z2037,Z5433,Z2037,Z2037⟩,⟨Z2778,Z7373,Z2778,Z2778⟩⟩,⟨⟨(R u24 Z372 24),Z3861,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u84 Z1441 84),(R Z4829 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2213 u44 44),(R Z5683 u103 103),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2956,(R (R Z7769 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4156,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6811 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3056⟩,⟨⟨(R u24 Z1108 24),(R Z4340 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,(R (R Z5252 u15 15) u79 79),Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z7050,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z4427,Z1167,Z1167⟩,⟨Z1943,(R (R Z5272 u15 15) u79 79),Z1943,Z1943⟩,⟨(R u84 Z2664 84),(R (R Z7151 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1358,Z1358⟩,⟨Z2070,Z5503,Z2070,Z2070⟩,⟨Z2817,(R (R Z7563 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z495,(R Z3978 u72 72),Z495,Z495⟩,⟨(R u93 Z1493 93),(R Z4859 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5772,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2988,(R (R Z7811 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4210 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1756,(R (R Z5208 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1205 24),(R Z4523 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1966,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨Z1392,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1392,Z1392⟩,⟨(R u109 Z2128 109),Z5579,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z7691,Z2846,Z2846⟩⟩,⟨⟨Z558,(R Z4015 u72 72),Z558,Z558⟩,⟨(R u93 Z1530 93),(R Z4885 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R Z5833 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3012,(R (R Z7839 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4232 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1801,(R (R Z5224 u15 15) u79 79),Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6924,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,Z4572,Z1278,Z1278⟩,⟨Z1998,(R (R Z5304 u15 15) u79 79),Z1998,Z1998⟩,⟨Z2763,(R (R Z7325 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3823,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1414,(R Z4808 u72 72),Z1414,Z1414⟩,⟨(R Z2183 u108 108),(R Z5628 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7741 u44 44) u108 108),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4048 u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6737,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3042⟩,⟨⟨Z1042,(R (R Z4252 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1834,(R (R Z5240 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,(R Z4644 u103 103),Z1333,Z1333⟩,⟨Z2041,Z5448,Z2041,Z2041⟩,⟨Z2782,(R (R Z7380 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1448 84),(R Z4835 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2231,Z5699,Z2231,Z2231⟩,⟨Z2962,(R (R Z7778 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4176,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),(R (R Z6832 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3076 u44 44)⟩,⟨⟨Z1128,Z4350,Z1128,Z1128⟩,⟨Z1867,(R (R Z5256 u15 15) u79 79),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z7064,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z4460,Z1191,Z1191⟩,⟨Z1948,(R (R Z5276 u15 15) u79 79),Z1948,Z1948⟩,⟨Z2668,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z249,Z3722,Z249,Z249⟩,⟨Z1368,(R Z4758 u72 72),Z1368,Z1368⟩,⟨(R (R Z2080 u72 72) u103 103),Z5516,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2828,(R (R Z7596 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R (R Z3984 u15 15) u72 72) u79 79),Z505,Z505⟩,⟨(R u29 Z1502 29),(R (R Z4868 u72 72) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z5792 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2993,(R (R Z7818 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨Z936,(R (R Z4215 u15 15) u79 79),Z936,Z936⟩,⟨Z1762,(R (R Z5212 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6892,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1215 24),Z4530,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1971,(R (R Z5292 u15 15) u79 79),Z1971,Z1971⟩,⟨(R Z2731 u125 125),(R (R Z7271 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z294 u72 72),Z3767,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1396,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1396,Z1396⟩,⟨Z2156,Z5585,Z2156,Z2156⟩,⟨(R u24 Z2853 24),Z7706,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4023 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),(R Z4894 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z5853,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,(R (R Z7850 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4237 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1814 u103 103),(R (R Z5228 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z4584,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2002,(R (R Z5308 u15 15) u79 79),Z2002,Z2002⟩,⟨Z2770,(R (R Z7346 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3842,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1420,(R Z4815 u72 72),Z1420,Z1420⟩,⟨Z2187,(R Z5655 u103 103),Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4130,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1604 u79 79),(R (R Z5069 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2409 109),Z6756,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3046⟩,⟨⟨(R u93 Z1076 93),Z4322,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R (R Z5244 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3679,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1343,Z4660,Z1343,Z1343⟩,⟨Z2045,Z5462,Z2045,Z2045⟩,⟨Z2786,(R (R Z7394 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1457 84),(R Z4840 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2235,Z5713,Z2235,Z2235⟩,⟨Z2971,(R (R Z7790 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4188,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5139,Z1723,Z1723⟩,⟨(R u49 Z2496 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3082⟩,⟨⟨Z1141,Z4362,Z1141,Z1141⟩,⟨Z1871,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1871,Z1871⟩,⟨Z2639,Z7099,Z2639,Z2639⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R Z4392 u103 103),Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R (R Z5265 u15 15) u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2653 u20 20),(R (R Z7127 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3689,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1350,Z4704,Z1350,Z1350⟩,⟨Z2050,Z5478,Z2050,Z2050⟩,⟨Z2797,(R (R Z7532 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z472 12),Z3881,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1477 29),(R Z4848 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2240 u108 108),Z5748,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2979,(R (R Z7798 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4199 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,Z5159,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),Z4508,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1954,(R (R Z5281 u15 15) u79 79),Z1954,Z1954⟩,⟨(R u84 Z2673 84),Z7185,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z263,Z3738,Z263,Z263⟩,⟨Z1383,(R Z4767 u72 72),Z1383,Z1383⟩,⟨(R u45 Z2089 45),Z5539,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2837 u103 103),(R (R Z7613 u44 44) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z510,(R Z3999 u72 72),Z510,Z510⟩,⟨(R u29 Z1507 29),(R Z4874 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z5805,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2998,(R (R Z7824 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1774,(R (R Z5217 u15 15) u79 79),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6898,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4540,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z1976,(R (R Z5297 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2748,(R (R Z7282 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1407,(R Z4799 u72 72),Z1407,Z1407⟩,⟨(R Z2162 u44 44),Z5605,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2869,(R (R Z7716 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z579 12),(R Z4035 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1555 29),(R (R Z5058 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),Z6713,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3032⟩,⟨⟨(R u84 Z1035 84),(R (R Z4242 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,(R (R Z5233 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,Z4604,Z1321,Z1321⟩,⟨Z2034,Z5420,Z2034,Z2034⟩,⟨Z2775,(R (R Z7363 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z363 24),Z3858,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u12 Z1432 12),(R Z4824 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2210 u44 44),Z5671,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2942 u125 125),(R (R Z7762 u64 64) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z722 u77 77),Z4146,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5092,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3051⟩,⟨⟨Z1095,Z4332,Z1095,Z1095⟩,⟨Z1854,(R (R Z5249 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1155 24),Z4416,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1936,Z1936⟩,⟨(R u84 Z2661 84),(R (R Z7138 u44 44) u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z4720,Z1355,Z1355⟩,⟨Z2056,Z5498,Z2056,Z2056⟩,⟨Z2805,(R (R Z7550 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨(R u93 Z1486 93),(R Z4856 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2985,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4206 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1752,Z5172,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,Z4519,Z1200,Z1200⟩,⟨Z1961,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1961,Z1961⟩,⟨(R Z2705 u61 61),(R (R Z7247 u64 64) u128 128),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨Z1389,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1389,Z1389⟩,⟨(R u109 Z2116 109),Z5558,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R (R Z7626 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z522 12),(R Z4011 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),(R (R Z4880 u72 72) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z5823 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3007,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z979,(R (R Z4227 u15 15) u79 79),Z979,Z979⟩,⟨Z1791,(R (R Z5221 u15 15) u79 79),Z1791,Z1791⟩,⟨(R u49 Z2529 49),Z6921,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u29 Z1260 29),Z4556,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1987,(R (R Z5301 u15 15) u79 79),Z1987,Z1987⟩,⟨Z2754,(R (R Z7291 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z321 u15 15),Z3803,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1411,(R Z4804 u72 72),Z1411,Z1411⟩,⟨Z2179,Z5618,Z2179,Z2179⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7731 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4043 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1568 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R (R Z6724 u44 44) u108 108),Z2382,Z2382⟩,Z3037⟩,⟨⟨(R u84 Z1039 84),(R (R Z4248 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,(R (R Z5237 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,(R Z4628 u103 103),Z1328,Z1328⟩,⟨Z2038,Z5434,Z2038,Z2038⟩,⟨Z2779,(R (R Z7376 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z375 u16 16),Z3862,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1443,(R (R Z4830 u72 72) u103 103),Z1443,Z1443⟩,⟨(R Z2214 u44 44),(R Z5684 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2957,(R (R Z7775 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4160 u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5111,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3061⟩,⟨⟨(R u24 Z1111 24),Z4342,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1863,(R (R Z5253 u15 15) u79 79),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z7055,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z4436,Z1186,Z1186⟩,⟨Z1945,(R (R Z5273 u15 15) u79 79),Z1945,Z1945⟩,⟨Z2665,(R (R Z7152 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1359,(R Z4755 u72 72),Z1359,Z1359⟩,⟨Z2073,Z5504,Z2073,Z2073⟩,⟨Z2818,(R (R Z7565 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z502,(R Z3980 u72 72),Z502,Z502⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z4860 u72 72) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2313 109),Z5777,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,(R (R Z7814 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z926,(R (R Z4211 u15 15) u79 79),Z926,Z926⟩,⟨Z1759,(R (R Z5209 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2516 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1209 24),(R Z4524 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1967,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨Z1393,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1393,Z1393⟩,⟨Z2133,Z5580,Z2133,Z2133⟩,⟨(R u24 Z2847 24),(R (R Z7698 u44 44) u108 108),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4016 u72 72),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),(R Z4886 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),(R Z5834 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3016,(R (R Z7845 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4234 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1811,(R (R Z5225 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z4575,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R (R Z5305 u15 15) u79 79),Z1999,Z1999⟩,⟨Z2764,Z7328,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3828,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1416 12),(R Z4809 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2184 u108 108),Z5632,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7747 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4122 u15 15) u79 79),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5066 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z6740,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3043⟩,⟨⟨(R u29 Z1044 29),Z4314,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R Z5241 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z7013,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3341⟩⟩,⟨⟨⟨Z139,Z3674,Z139,Z139⟩,⟨Z1335,(R Z4648 u103 103),Z1335,Z1335⟩,⟨Z2042,Z5455,Z2042,Z2042⟩,⟨Z2783,(R (R Z7381 u44 44) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1450 84),(R Z4836 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2232,Z5701,Z2232,Z2232⟩,⟨Z2964,(R (R Z7779 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4178,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5121,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6833,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z1131,Z4354,Z1131,Z1131⟩,⟨(R Z1868 u108 108),(R (R Z5257 u15 15) u79 79),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2626,Z7065,Z2626,Z2626⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,Z4464,Z1192,Z1192⟩,⟨Z1949,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1949,Z1949⟩,⟨(R u84 Z2669 84),(R (R Z7169 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z256,Z3724,Z256,Z256⟩,⟨Z1369,(R (R Z4760 u72 72) u103 103),Z1369,Z1369⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5524 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2831,(R (R Z7598 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z506 u76 76),(R Z3990 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1503 29),(R Z4869 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R Z5795 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,(R (R Z7819 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4216 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1763,(R (R Z5213 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6893,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1216 24),Z4531,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1972,(R (R Z5293 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2734,(R (R Z7273 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),Z3769,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1400,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1400,Z1400⟩,⟨(R Z2157 u44 44),Z5587,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u24 Z2856 24),(R (R Z7711 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4024 u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),(R Z4899 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z5857,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3028⟩,⟨⟨(R u84 Z1025 84),(R (R Z4238 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1815,(R (R Z5229 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z4592 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R (R Z5309 u15 15) u79 79),Z2030,Z2030⟩,⟨Z2771,Z7347,Z2771,Z2771⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨(R u12 Z1423 12),(R (R Z4818 u72 72) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2188 u108 108),Z5657,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4134,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1606,(R (R Z5070 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2411 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3047⟩,⟨⟨(R u93 Z1077 93),Z4323,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z5245 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3680,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1344,Z4664,Z1344,Z1344⟩,⟨Z2046,Z5464,Z2046,Z2046⟩,⟨Z2787,(R (R Z7396 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z3877,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1462 u76 76),(R (R Z4841 u72 72) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2236 u108 108),(R Z5729 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2973,(R (R Z7793 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4194 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z5144,Z1729,Z1729⟩,⟨(R u49 Z2497 49),Z6848,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3087⟩,⟨⟨(R Z1142 u88 88),Z4364,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5261 u15 15) u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2645,(R (R Z7100 u44 44) u108 108),Z2645,Z2645⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z4406,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5266 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2654 u20 20),(R (R Z7130 u44 44) u108 108),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z4712,Z1352,Z1352⟩,⟨Z2051,(R Z5484 u103 103),Z2051,Z2051⟩,⟨Z2801,(R (R Z7538 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u12 Z475 12),Z3882,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4851 u72 72) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2297 45),Z5751,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,(R (R Z7799 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4200 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1749,Z5162,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),Z4510,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R (R Z5282 u15 15) u79 79),Z1956,Z1956⟩,⟨(R u84 Z2674 84),Z7224,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨Z1384,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1384,Z1384⟩,⟨(R u45 Z2096 45),Z5547,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2838 u103 103),(R (R Z7614 u44 44) u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4002 u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),(R Z4875 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z5807,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1784,(R (R Z5218 u15 15) u79 79),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4542,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z1978,(R (R Z5298 u15 15) u79 79),Z1978,Z1978⟩,⟨Z2749,Z7284,Z2749,Z2749⟩⟩,⟨⟨Z304,Z3794,Z304,Z304⟩,⟨Z1408,(R Z4800 u72 72),Z1408,Z1408⟩,⟨Z2170,Z5608,Z2170,Z2170⟩,⟨Z2872,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4036 u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1557 29),(R (R Z5059 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3033⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z4243 u15 15) u79 79),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1822,(R (R Z5234 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,Z4608,Z1322,Z1322⟩,⟨Z2035,Z5427,Z2035,Z2035⟩,⟨Z2776,(R (R Z7369 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z365 24),Z3859,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1435 u20 20),(R Z4825 u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R Z2211 u44 44),Z5677,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2946,(R (R Z7765 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z819 80),Z4148,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1659,Z5096,Z1659,Z1659⟩,⟨(R (R Z2457 u16 16) u44 44),Z6796,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3052⟩,⟨⟨(R u24 Z1096 24),Z4334,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1856,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1158 24),Z4420,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,(R (R Z5270 u15 15) u79 79),Z1937,Z1937⟩,⟨Z2662,(R (R Z7145 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z4724,Z1356,Z1356⟩,⟨Z2067,Z5499,Z2067,Z2067⟩,⟨Z2807,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨(R u93 Z1489 93),(R Z4857 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z5761 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2986,(R (R Z7807 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4207 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1753,Z5179,Z1753,Z1753⟩,⟨(R u113 Z2513 113),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1203 24),Z4520,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1962,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z3760,Z282,Z282⟩,⟨Z1390,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1390,Z1390⟩,⟨(R u109 Z2121 109),(R Z5563 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z7689,Z2843,Z2843⟩⟩,⟨⟨(R Z538 u15 15),(R Z4012 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1528 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z5824 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3009,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z980,(R (R Z4230 u15 15) u79 79),Z980,Z980⟩,⟨Z1799,(R (R Z5222 u15 15) u79 79),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6922,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1266 29),(R Z4560 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1989,(R (R Z5302 u15 15) u79 79),Z1989,Z1989⟩,⟨Z2757,(R (R Z7292 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z323,Z3806,Z323,Z323⟩,⟨Z1412,(R (R Z4805 u72 72) u103 103),Z1412,Z1412⟩,⟨Z2180,Z5619,Z2180,Z2180⟩,⟨(R Z2889 u88 88),(R (R Z7734 u44 44) u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z671,(R Z4044 u72 72),Z671,Z671⟩,⟨(R u93 Z1580 93),(R (R Z5063 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3038⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z4250 u15 15) u79 79),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1830,(R (R Z5238 u15 15) u79 79),Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,(R Z4636 u103 103),Z1329,Z1329⟩,⟨Z2039,Z5437,Z2039,Z2039⟩,⟨Z2780,(R (R Z7377 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1444 84),(R Z4831 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2229,(R Z5686 u103 103),Z2229,Z2229⟩,⟨Z2958,(R (R Z7776 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4164,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6829,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3067⟩,⟨⟨Z1114,Z4344,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R (R Z5254 u15 15) u79 79),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2615 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,Z4444,Z1187,Z1187⟩,⟨Z1946,(R (R Z5274 u15 15) u79 79),Z1946,Z1946⟩,⟨Z2666,(R (R Z7154 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z244 u77 77),Z3719,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1360,(R Z4756 u72 72),Z1360,Z1360⟩,⟨(R (R Z2078 u72 72) u103 103),Z5505,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2820,(R (R Z7587 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z503,(R (R (R Z3982 u15 15) u72 72) u79 79),Z503,Z503⟩,⟨Z1500,(R Z4863 u72 72),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5778,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R (R Z7816 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z927,(R (R Z4212 u15 15) u79 79),Z927,Z927⟩,⟨Z1760,(R (R Z5210 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z6888,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1210 24),Z4526,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1968,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3764,Z292,Z292⟩,⟨Z1394,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1394,Z1394⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,⟨(R u24 Z2850 24),(R (R Z7704 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4019 u72 72) u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),(R Z4887 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),(R Z5836 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3018,(R (R Z7847 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4235 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1812 u103 103),(R (R Z5226 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z6926,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z4576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2000,(R (R Z5306 u15 15) u79 79),Z2000,Z2000⟩,⟨Z2768,Z7343,Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3829,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1417,(R Z4810 u72 72),Z1417,Z1417⟩,⟨(R Z2185 u108 108),Z5638,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4123 u15 15) u79 79),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3044⟩,⟨⟨Z1065,Z4318,Z1065,Z1065⟩,⟨(R Z1840 u44 44),(R (R Z5242 u15 15) u79 79),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1337,Z4656,Z1337,Z1337⟩,⟨Z2043,Z5460,Z2043,Z2043⟩,⟨Z2784,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z4837 u72 72),Z1452,Z1452⟩,⟨Z2233,Z5702,Z2233,Z2233⟩,⟨Z2965,(R (R Z7780 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4180,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5123,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z1139,Z4356,Z1139,Z1139⟩,⟨(R Z1869 u108 108),(R (R Z5258 u15 15) u79 79),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2628,(R (R Z7067 u64 64) u128 128),Z2628,Z2628⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z4468,Z1193,Z1193⟩,⟨Z1950,(R (R Z5278 u15 15) u79 79),Z1950,Z1950⟩,⟨(R u84 Z2670 84),(R (R Z7171 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z260,Z3733,Z260,Z260⟩,⟨Z1370,(R Z4761 u72 72),Z1370,Z1370⟩,⟨(R Z2082 u72 72),Z5527,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2834 u103 103),(R (R Z7605 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R Z3991 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1504 29),(R Z4871 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5799,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R (R Z7820 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4218 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1765,Z1765⟩,⟨Z2522,(R (R Z6894 u44 44) u108 108),Z2522,Z2522⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1217 24),Z4534,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1973,(R (R Z5294 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2736,(R (R Z7275 u44 44) u108 108),Z2736,Z2736⟩⟩,⟨⟨(R Z296 u72 72),Z3771,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1402,Z1402⟩,⟨(R Z2158 u44 44),Z5593,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u24 Z2859 24),(R (R Z7712 u44 44) u108 108),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4027 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1536 93),(R Z4901 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z5859,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3029⟩,⟨⟨(R u84 Z1029 84),(R (R Z4239 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),(R (R Z5230 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z4595,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2031,(R (R Z5310 u15 15) u79 79),Z2031,Z2031⟩,⟨Z2772,Z7351,Z2772,Z2772⟩⟩,⟨⟨(R u24 Z356 24),Z3848,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u12 Z1425 12),(R Z4819 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2189,Z5660,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4136,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5071 u15 15) u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z6771,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3048⟩,⟨⟨(R u93 Z1082 93),Z4326,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R (R Z5246 u15 15) u79 79),Z1848,Z1848⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3378⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3682,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1347,Z4667,Z1347,Z1347⟩,⟨Z2047,Z5474,Z2047,Z2047⟩,⟨Z2793,(R (R Z7397 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z4842 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u108 108),Z5740,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2975,(R (R Z7795 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4195 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z5148,Z1730,Z1730⟩,⟨(R u49 Z2505 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3093⟩,⟨⟨(R Z1143 u88 88),Z4378,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5262 u15 15) u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2650 u20 20),(R (R Z7106 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z4408,Z1148,Z1148⟩,⟨Z1924,(R (R Z5267 u15 15) u79 79),Z1924,Z1924⟩,⟨Z2659,(R (R Z7136 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,Z4714,Z1353,Z1353⟩,⟨Z2052,(R Z5486 u103 103),Z2052,Z2052⟩,⟨Z2802,(R (R Z7545 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z476,Z3883,Z476,Z476⟩,⟨(R u93 Z1484 93),(R Z4852 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z5752,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,(R (R Z7800 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4202 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1750,(R Z5168 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),Z4514,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,(R (R Z5283 u15 15) u79 79),Z1957,Z1957⟩,⟨Z2675,Z7240,Z2675,Z2675⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨Z1385,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1385,Z1385⟩,⟨(R u109 Z2110 109),(R Z5551 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),(R (R Z7616 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,(R Z4006 u72 72),Z512,Z512⟩,⟨(R u29 Z1509 29),(R (R Z4876 u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5809,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1788,(R (R Z5219 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u49 Z2527 49),Z6907,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z4546,Z1254,Z1254⟩,⟨Z1983,(R (R Z5299 u15 15) u79 79),Z1983,Z1983⟩,⟨Z2750,(R (R Z7289 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z307,Z3795,Z307,Z307⟩,⟨Z1409,(R Z4802 u72 72),Z1409,Z1409⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨Z2878,(R (R Z7726 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4039 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1564 29),(R (R Z5060 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6722,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3034⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4246 u15 15) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1824,(R (R Z5235 u15 15) u79 79),Z1824,Z1824⟩,⟨Z2574,(R (R Z6994 u44 44) u108 108),Z2574,Z2574⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,Z4616,Z1323,Z1323⟩,⟨Z2036,Z5432,Z2036,Z2036⟩,⟨Z2777,(R (R Z7370 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u24 Z369 24),Z3860,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1440,(R Z4826 u72 72),Z1440,Z1440⟩,⟨(R Z2212 u44 44),(R Z5681 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,(R (R Z7767 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4152,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5099,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6799 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3054⟩,⟨⟨(R u24 Z1107 24),(R Z4338 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,(R (R Z5251 u15 15) u79 79),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,Z4426,Z1161,Z1161⟩,⟨Z1940,(R (R Z5271 u15 15) u79 79),Z1940,Z1940⟩,⟨(R u84 Z2663 84),Z7148,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z4732,Z1357,Z1357⟩,⟨Z2068,Z5501,Z2068,Z2068⟩,⟨Z2815,(R (R Z7560 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z492,Z3946,Z492,Z492⟩,⟨(R u93 Z1490 93),(R Z4858 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z5764 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z7808,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4208 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1755,Z5189,Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1204 24),(R Z4522 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1963,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨Z1391,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2122 109),(R Z5564 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2844 24),(R (R Z7690 u44 44) u108 108),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z554,(R Z4014 u72 72),Z554,Z554⟩,⟨(R u93 Z1529 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),(R Z5832 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3011,(R (R Z7836 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z988,(R (R Z4231 u15 15) u79 79),Z988,Z988⟩,⟨Z1800,(R (R Z5223 u15 15) u79 79),Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6923,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),Z4564,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,(R (R Z5303 u15 15) u79 79),Z1996,Z1996⟩,⟨Z2762,(R (R Z7313 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R Z325 u15 15),Z3813,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1413,(R Z4806 u72 72),Z1413,Z1413⟩,⟨Z2182,Z5622,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7740 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4047 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5064 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),Z6734,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3041⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z4251 u15 15) u79 79),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1831,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R Z4643 u103 103),Z1330,Z1330⟩,⟨Z2040,Z5445,Z2040,Z2040⟩,⟨Z2781,(R (R Z7378 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1446,(R Z4834 u72 72),Z1446,Z1446⟩,⟨Z2230,Z5694,Z2230,Z2230⟩,⟨Z2959,(R (R Z7777 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4174,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5117,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2470 80),Z6831,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z1120,Z4346,Z1120,Z1120⟩,⟨(R Z1866 u108 108),(R (R Z5255 u15 15) u79 79),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2616 113),Z7062,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,Z4452,Z1190,Z1190⟩,⟨Z1947,(R (R Z5275 u15 15) u79 79),Z1947,Z1947⟩,⟨(R u84 Z2667 84),(R (R Z7156 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z247,Z3721,Z247,Z247⟩,⟨Z1364,(R Z4757 u72 72),Z1364,Z1364⟩,⟨(R (R Z2079 u72 72) u103 103),Z5511,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2822,(R (R Z7590 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z504,(R (R (R Z3983 u15 15) u72 72) u79 79),Z504,Z504⟩,⟨(R u29 Z1501 29),(R Z4864 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z5790 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R (R Z7817 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z934,(R (R Z4213 u15 15) u79 79),Z934,Z934⟩,⟨Z1761,(R (R Z5211 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6891,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1211 24),Z4527,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1969,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z7269,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,Z3765,Z293,Z293⟩,⟨Z1395,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1395,Z1395⟩,⟨Z2144,Z5582,Z2144,Z2144⟩,⟨Z2852,(R (R Z7705 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4020 u72 72) u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1533 93),(R Z4888 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),(R Z5837 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,(R (R Z7848 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4236 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1813 u103 103),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z4580,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,(R (R Z5307 u15 15) u79 79),Z2001,Z2001⟩,⟨Z2769,Z7345,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3830,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1419 12),(R Z4811 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2186 u108 108),Z5644,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4124 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1594 93),(R (R Z5068 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3045⟩,⟨⟨(R u93 Z1070 93),Z4319,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1843 u44 44),(R (R Z5243 u15 15) u79 79),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2588 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3677,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1341,Z4659,Z1341,Z1341⟩,⟨Z2044,Z5461,Z2044,Z2044⟩,⟨Z2785,Z7383,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1454 84),(R Z4838 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2234,Z5704,Z2234,Z2234⟩,⟨Z2970,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4184,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5132,Z1712,Z1712⟩,⟨(R u49 Z2493 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3080⟩,⟨⟨Z1140,Z4358,Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R (R Z5259 u15 15) u79 79),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2633,Z7085,Z2633,Z2633⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,Z4478,Z1194,Z1194⟩,⟨Z1951,(R (R Z5279 u15 15) u79 79),Z1951,Z1951⟩,⟨Z2671,Z7180,Z2671,Z2671⟩⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,⟨Z1380,(R Z4765 u72 72),Z1380,Z1380⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨Z2835,Z7608,Z2835,Z2835⟩⟩,⟨⟨(R Z508 u76 76),(R Z3994 u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1505 29),(R Z4872 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5800,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2996,(R (R Z7821 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4219 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1770,(R (R Z5215 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6895,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1221 24),Z4538,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1974,(R (R Z5295 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2737,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R Z297 u72 72),Z3773,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1405,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1405,Z1405⟩,⟨(R Z2159 u44 44),Z5595,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2861 u64 64),(R (R Z7713 u44 44) u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4032 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1553,(R Z4902 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z5864,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3030⟩,⟨⟨(R u84 Z1030 84),(R (R Z4240 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R (R Z5231 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z4596,Z1304,Z1304⟩,⟨Z2032,(R (R Z5311 u15 15) u79 79),Z2032,Z2032⟩,⟨Z2773,(R (R Z7352 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨Z1426,(R Z4822 u72 72),Z1426,Z1426⟩,⟨Z2203,Z5662,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4140,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1638 80),(R (R Z5072 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6772 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3049⟩,⟨⟨(R u93 Z1083 93),Z4327,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R (R Z5247 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3683,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1348,Z4668,Z1348,Z1348⟩,⟨Z2048,Z5475,Z2048,Z2048⟩,⟨Z2795,(R (R Z7500 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z465,Z3879,Z465,Z465⟩,⟨(R u29 Z1469 29),(R Z4846 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2238 u108 108),Z5742,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2976,(R (R Z7796 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4196 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5150,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z1144 u88 88),Z4386,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5263 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u20 20),Z7120,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34144 ok34144)
