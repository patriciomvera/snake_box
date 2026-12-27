import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s39895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 1044936275599753272) (lf 57349)) (node (lf 127005875364007) (lf 819749700650844188) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 9298122893429356281928) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841))) (node (node (lf 1188989884648439812) (lf 3277175) (lf 17181573208) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 9371864810638310735902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 891797947766325260) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 140751448113160) (lf 1990771) (lf 1990771))) (node (node (lf 46732801122323) (lf 1409059) (lf 46732801122323) (lf 46732801122323)) (node (lf 499739) (lf 963870387358842934) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 891790799464349710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 123157382692916) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 1044942876092203076) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 747687704002871332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1153030369411907652) (lf 1597579)) (node (lf 828755251310133384) (lf 8264961085922410414108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886871693) (lf 9150593984532266614870) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020815994978472) (lf 936825697433911304) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624500363) (lf 3408255) (lf 1099005860212703320) (lf 13624500363)) (node (lf 134702322573461) (lf 11678318670) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 698139315632504846) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389300) (lf 1152999579327774732) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14295408773) (lf 1597614) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 1117004869317623884) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 138002669273124) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1098956382323769358) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 963882483530252364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 136351656640566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1098992669294493732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 1044942873609175108) (lf 11074084997)) (node (lf 130303739125901) (lf 9371900838335818137628) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 828747552714588168) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 936831194992132104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707914) (lf 1135014318951071772) (lf 1071986461606002796) (lf 918828892453707914)) (node (lf 65424767508519) (lf 14362673238) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1130531059349127182) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 1062963870664851468) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044239291965446) (lf 900827140072210486) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1135011022027194524) (lf 1008906383766847542) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832738461) (lf 138002669289510) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 1062930883168370708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 138551552344142) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 138551887888456) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 138004548681836) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 882796792335859750) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 1062958370959065158) (lf 4764852231)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1098963530357309448) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 936856483759947784) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739465) (lf 1135014319085289502) (lf 1006739465) (lf 1006739465)) (node (lf 1405189058262908980) (lf 1144030864859971668) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526426865737) (lf 891797948303196180) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975031351) (lf 747675611388231694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 14227767331) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1614019) (lf 112161863614540) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 1062950677531951160) (lf 15101321375) (lf 15101321375)) (node (lf 141304358969569) (lf 936857584211116054) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229502117) (lf 1135030262339436640) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 130852286480472) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 1153049059096592422) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 140749837107256) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 963864888726962204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 1135019264605536332) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 138004547944556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 3449251) (lf 127557308432488) (lf 13490004101)) (node (lf 64325255864357) (lf 9298275992726942973982) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 137998105247756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8707908112678497615880) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801122309) (lf 109964250415176) (lf 46732801122309) (lf 46732801122309)) (node (lf 1007679) (lf 13423181896) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1062934734277804054) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 1071971070053826574) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164980977407000588) (lf 109964249645128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 7896107282434980642868) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1071964473856475204) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 882795692824231972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1071971073677705284) (lf 872488965)) (node (lf 1044936279962468488) (lf 10469621788) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510062301325) (lf 137998775836694) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 7231763262812585050120) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263557) (lf 13086867491) (lf 129750291808344) (lf 1946263557)) (node (lf 134702591025301) (lf 954862088324022324) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 747682759824424974) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905641320629) (lf 936849886958518284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136348821) (lf 139651064381566) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 963886880033259604) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130531060825522212) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 1153003977911222292) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 1117004870861127756) (lf 14966841503) (lf 14966841503)) (node (lf 118210990497927) (lf 9150485880549023481910) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1071965573368102982) (lf 1925283) (lf 1925283)) (node (lf 3277079) (lf 1071946878650351652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1153051260133146692) (lf 13221601413)) (node (lf 130304812884109) (lf 9372062967922403770396) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339946054) (lf 891797947497889800) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590573) (lf 936838891573641224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080497675) (lf 10603749406) (lf 140753863884916) (lf 2080497675)) (node (lf 93696104730988573316399126) (lf 17047027838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122060220809366) (lf 85221681577998) (lf 122060220809366) (lf 122060220809366)) (node (lf 9298276040563618382004) (lf 1062926485121859596) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671546503) (lf 1135007169977540662) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 13691633740) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529086) (lf 140747421433876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1315079680977813508) (lf 1008922877850550356) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729259970569) (lf 117661435084876) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 138005085552756) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 936857585284857894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 1153049061244076102) (lf 9597689991)) (node (lf 1071952929991475342) (lf 819741998834958366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 140747891343368) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 1153029265873731592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 149534520999944) (lf 1376419) (lf 149534520999944) (lf 149534520999944)) (node (lf 12416639157) (lf 1144050656069271672) (lf 12416639157) (lf 12416639157)) (node (lf 12691900403601495457864) (lf 85222083985428) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2039929) (lf 9002839848374808018958) (lf 2039929) (lf 2039929))) (node (node (lf 1237129) (lf 14362894422) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 136351119769678) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446814) (lf 138001058283576) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1157564759124410592) (lf 114359276584982) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 123159664394326) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 16845291608) (lf 7449927751) (lf 7449927751)) (node (lf 3277113) (lf 882806687940509752) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1062950675048923192) (lf 1335429)) (node (lf 128104447402149) (lf 11678220316) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124496039062568972) (lf 9372081008709192351820) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 138004682162286) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 3391869) (lf 129756331688044) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 1409192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 1071941932861472780) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306159701) (lf 1062924286769856520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12147925139) (lf 116559776604244) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 14362706006) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 140747891458070) (lf 2056403) (lf 2056403)) (node (lf 140754200461496) (lf 1044913185855569934) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14832345229) (lf 1008916280780783688) (lf 14832345229) (lf 14832345229)) (node (lf 8412634141899923931268) (lf 8265096207105371308084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 140750642249755) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 936857585150640164) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1044942872669519940) (lf 1409392645)) (node (lf 11745468587) (lf 136349911810076) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1130481580922486792) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 8559928836122088685576) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 10940022812) (lf 140753863868504) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 900819992307105846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 882790748645785614) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 882782498684698636) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30238650327047) (lf 900827139937992756) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107765) (lf 1144050656337707128) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 936856484565254164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843359) (lf 1144026468625399884) (lf 1843359) (lf 1843359)) (node (lf 1035937878814244998) (lf 963870381587415094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 138001997807686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 8707908128071660404772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 114362497564742) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 1134999475678314526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879339913230) (lf 85221278679048) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135037413930598572) (lf 936839991085285384) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911371) (lf 86866653634590) (lf 96217938911371) (lf 96217938911371)) (node (lf 855785096552530070) (lf 1135017068535447624) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287348821) (lf 698140415546802196) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511283) (lf 1153055654421626892) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14429642887) (lf 13422362691) (lf 14429642887) (lf 14429642887)) (node (lf 12819226783) (lf 15033811040) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 137999850324006) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887615) (lf 1153012774138593302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927598900822020) (lf 1135023667417153620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 139651667968076) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 16846028918) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1062963872409681958) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 1153052359779008582) (lf 10134610055)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1130484879725854732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654017663150) (lf 9002902895471056437256) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12013707411) (lf 112163273637964) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 900818893063913524) (lf 16711622839) (lf 16711622839)) (node (lf 761939) (lf 1130533258775068692) (lf 761939) (lf 761939)) (node (lf 66528440295513) (lf 936856484162600974) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1515669) (lf 16644333688) (lf 1515669) (lf 1515669)) (node (lf 46734412128261) (lf 100067638165556) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 114362363183131) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 82471291650070) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192639614982) (lf 1144052856904466556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8707755016679445807160) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 936857587298123844) (lf 1335431)) (node (lf 101716168319113) (lf 98966515908636) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 9371909876321398472788) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425576) (lf 17181139062) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3506557) (lf 140753864622196) (lf 11476770955)) (node (lf 101716973740197) (lf 139649520828542) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 85221547360268) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867061) (lf 140746616127496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 139649520484419) (lf 10537312389) (lf 10537312389)) (node (lf 1564843) (lf 17047060606) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130511269615927332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 140747018534926) (lf 2056315) (lf 2056315))) (node (node (lf 10551816850382935736334) (lf 1144024269602144328) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 47834058006599) (lf 12214452278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 114362498113606) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 114360215863332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 107760059088964) (lf 4630683653)) (node (lf 15772016811) (lf 9150503880653881835548) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 738675560167014408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501035) (lf 7305577260705321746440) (lf 8389501035) (lf 8389501035))) (node (node (lf 112711552966797) (lf 918841536836894748) (lf 1153052362060709992) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 13423149128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 114359612325902) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205941) (lf 891789697939456012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256632915856606773254) (lf 1116991674574110772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 12215238710) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653501) (lf 1044949472692207636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 319523) (lf 117660831105102) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 116561655005256) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 16846028888) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 1153055656032239652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1098992671576195142) (lf 2617319431)) (node (lf 131403384971431) (lf 819750800296689694) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027423944) (lf 1062934733338279944) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413527748780) (lf 7305739390291907379208) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95667109314694) (lf 1008893184392585246) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 1135019267558703180) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1130494775867523092) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440148023) (lf 936831195394785294) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145171) (lf 639011) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 109962840358984) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 114361558589496) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099197104318) (lf 882787996242837526) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063557) (lf 1117010363385823299) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614601) (lf 16643981390) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 138004279394392) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1098969576328855590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 129756331606104) (lf 13355901063)) (node (lf 16308936883) (lf 138549069316126) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 1130494775330652172) (lf 64327135158293) (lf 64327135158293)) (node (lf 909421) (lf 1062963870396416008) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 123158389915744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1135006073687605300) (lf 16711622825) (lf 16711622825)) (node (lf 680011) (lf 140754333892628) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 936857583674245134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 237595) (lf 16912769148) (lf 237595) (lf 237595)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 107758045659163) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260675) (lf 1153049058022850582) (lf 3260675) (lf 3260675))) (node (node (lf 127005338443943) (lf 9297870667660967264284) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 139654620758136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1062963873617641528) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 1062950674377670712) (lf 155653)) (node (lf 127005338427527) (lf 11544002588) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 9371909869724328706120) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 1099008061853302892) (lf 8121032805) (lf 8121032805))) (node (node (lf 11342520455) (lf 3309943) (lf 1062977069367787624) (lf 11342520455)) (node (lf 1482805) (lf 1144001175227056158) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1044909887320686600) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 1409187) (lf 29139004465157) (lf 29139004465157)) (node (lf 1007677) (lf 1116992774689718326) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 114359612391446) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 114358739468302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 136351522422836) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821469) (lf 1130531062973005892) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 936849888569131044) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3539279) (lf 114362363347012) (lf 1597587)) (node (lf 1044936279962468516) (lf 9150404801462079504412) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 9372062999808240975958) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 630578720528236552) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 127551268520024) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 819754099502661684) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 698140415144149006) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 936830095748923404) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295670933) (lf 109964250431560) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 1135019267827138636) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 90170356072484) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 1153055654555844622) (lf 2089211) (lf 2089211))) (node (node (lf 10671546511) (lf 1008918477656555596) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 138550679928886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 114360216109092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 1153049061109858372) (lf 13221568645)) (node (lf 103915460010125) (lf 9150593952646429409308) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 1130504670667014152) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 8707538817509052563464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980775231620) (lf 1144021518205829148) (lf 1099008059370274924) (lf 7527046286980775231620)) (node (lf 65424767508503) (lf 15033761888) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 1062934733740933134) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 1098992667683880972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546515) (lf 954863182198366262) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1116992774823936054) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 137999850078246) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 140747421188116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 139651399532616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 130855843618926) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8560172046994641551398) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 108859570716742) (lf 2617434119)) (node (lf 131404458745999) (lf 7822230222052832739358) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1130537656016338952) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324303) (lf 882780299661443080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 122893) (lf 1144001175226966046) (lf 122893) (lf 122893)) (node (lf 171531867463734) (lf 1117010366607327318) (lf 171531867463734) (lf 171531867463734)) (node (lf 66526963769417) (lf 1130512368053829652) (lf 66526963769417) (lf 66526963769417)) (node (lf 65427854778423) (lf 7305739393590442262542) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1237141) (lf 14227767363) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 1144026467216113740) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751841) (lf 8560181045397803286550) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412490009117514285188) (lf 1135030259721961539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 136353669906516) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 138004682096728) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1062940779444273190) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 9003056044246666379320) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1116987276057837596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 9150539935839179931724) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 140754334613612) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13490266249) (lf 3187075) (lf 140753059315816) (lf 13490266249)) (node (lf 64325255864341) (lf 11678351528) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 1044920335097200652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 9003056017858387312648) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 112161730093132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558540946620442) (lf 13691617356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 1130534358420930582) (lf 2056415) (lf 2056415)) (node (lf 141303956185273) (lf 1098992667818098702) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164998020038606868) (lf 954873085252239432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377182341) (lf 9150485879449511854132) (lf 125908377182341) (lf 125908377182341)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1098992671441977412) (lf 1409359877)) (node (lf 1044936279962452104) (lf 116558702215196) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323533) (lf 698134917183275016) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 7305550239107557474312) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167620109) (lf 878288799225069596) (lf 140753326932056) (lf 5167620109)) (node (lf 103915996881045) (lf 1116991674909655092) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 1130494775464869902) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664576213) (lf 1153022669072302092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957683957892) (lf 12080021539) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150015983770) (lf 1135023665873649748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1062939682415673380) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 936838892378947604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 1135019264605519939) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 9371846809433940754486) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851)) (node (lf 3293463) (lf 1098968476817227812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 1153052359644790852) (lf 11074183301)) (node (lf 846771849111306380) (lf 9372080982320913285148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322848423038629232654) (lf 1130512367248523272) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307497500845) (lf 738665111585325064) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497671) (lf 13087522846) (lf 2080497671) (lf 2080497671)) (node (lf 101717107859607) (lf 954873083440300104) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211594469526) (lf 137998239711246) (lf 118211594469526) (lf 118211594469526)) (node (lf 9150688575524852891828) (lf 1098955282677694476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282224791) (lf 1144014369366499382) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 1425486) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 1130534359494672422) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902398014) (lf 936838892513165334) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1315106070263537698) (lf 1117009263874179139) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57730333745161) (lf 123158993305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 13959610395) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 891803991590617126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 9003074066341757288518) (lf 10134560903)) (node (lf 1071961176664260750) (lf 109961766567966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 140754333794312) (lf 16309215443) (lf 16309215443)) (node (lf 139654017663206) (lf 936857583271591944) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 1597608) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 1425580) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987498056) (lf 137998642118676) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440393833) (lf 828740404681048078) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1515671) (lf 15033720928) (lf 1515671) (lf 1515671)) (node (lf 46734412161093) (lf 1117010367009980502) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 140754334187576) (lf 1843297) (lf 1843297)) (node (lf 141304291885280) (lf 140751448227862) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1324087979878400006) (lf 1144050653250650179) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1044949476249747592) (lf 136353804124246) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927719) (lf 17181139032) (lf 7449927719) (lf 7449927719)) (node (lf 3309881) (lf 8707746009480191049784) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1098979472067952696) (lf 1597573)) (node (lf 101716168335497) (lf 918829991964803100) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601153036) (lf 1117009263874179150) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108474212521) (lf 140754334629998) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5033271307) (lf 3416479) (lf 140753327751276) (lf 5033271307)) (node (lf 93091568025198314593337380) (lf 109962706878536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1130534357749841932) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 1153051256106614792) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408787) (lf 123156845822019) (lf 14295408787) (lf 14295408787)) (node (lf 1548443) (lf 15033794656) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 140754333909014) (lf 1728667) (lf 1728667)) (node (lf 136905574121656) (lf 1062927584633487374) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 121506572181645) (lf 1135017065582231619) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 9150593965840568942644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 140750642962500) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 891802892078989348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 1062957271447437380) (lf 2483134469)) (node (lf 11611234443) (lf 138548935098396) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 698139315229851656) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 9002650693891923230728) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 10469531676) (lf 17180835928) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 963870387090407478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 1130511268139532302) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 8560172032700990390284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836371463) (lf 107214463942708) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107741) (lf 1144052855360962684) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 137999716106276) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719069) (lf 1153029266679037972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843357) (lf 116553870327875) (lf 1843357) (lf 1843357)) (node (lf 8486466154191170060422) (lf 1144014369366589494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 140750777180230) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 1153049058962374692) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1044949476047650886) (lf 1105927)) (node (lf 8707709974640019669132) (lf 11544018974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 137997836812296) (lf 123709085556937) (lf 123709085556937)) (node (lf 1067481769849749676) (lf 747672310840082440) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911367) (lf 107212987547678) (lf 96217938911367) (lf 96217938911367)) (node (lf 828762948696850582) (lf 1144024267790205000) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106603593) (lf 1130485979774369812) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440377399) (lf 140746884562956) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 16644423800) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 140754334040102) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118554334) (lf 936849887629606934) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 99517413531813) (lf 1144030862041055299) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 14227767374) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 17181573275) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 114360350326822) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 1153055658313941062) (lf 11208351879)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 139654017630382) (lf 1153030365385375752) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161191059) (lf 116559507521571) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 918833291573428276) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 1130534358286712852) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 882783598196326414) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416360585) (lf 16643981379) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115943860034904130) (lf 7379517383576880857140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818524) (lf 114362363895876) (lf 193520556818524) (lf 193520556818524)) (node (lf 3187075) (lf 140747555405846) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 774706007795548188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 138553498501216) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1153030368606601272) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 891820484265033796) (lf 1597575)) (node (lf 128105521160357) (lf 100066027552796) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 17181925494) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3539325) (lf 17181573238) (lf 13624254603)) (node (lf 134702591025331) (lf 100067236446262) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 137998105493516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 7305550241306580729868) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990677) (lf 1425443) (lf 12147990677) (lf 12147990677)) (node (lf 1564827) (lf 918844286689706056) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 891802896575283236) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1153049057485979662) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 112163272900684) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 56630687948871) (lf 116560447045686) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 138002669551686) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1044949473765949476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 140750642413636) (lf 4630814725)) (node (lf 15771984011) (lf 9371864809538799108124) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 936830095480487944) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774704907278172292) (lf 107212853329948) (lf 1099005860347019368) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 13691584588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 114358739755022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641074869) (lf 1153030365653811212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777031044682629126) (lf 12214255651) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 900819992709759030) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 891803996086911014) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 1098992668220751892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 123158389325902) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 127557308735592) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 140748495175716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 114362497810502) (lf 4764803079)) (node (lf 131403384971407) (lf 11678236702) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034097868) (lf 1130533257969762312) (lf 15034097868) (lf 15034097868)) (node (lf 1957999) (lf 936849886690082824) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988618) (lf 1116979577060089886) (lf 95668115988618) (lf 95668115988618)) (node (lf 66524279136309) (lf 963886879764824148) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1130504671472320532) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975260759) (lf 936838891976294414) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 1335374) (lf 100615985488007) (lf 100615985488007)) (node (lf 581699) (lf 963880283097710664) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 138002669436984) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 8560172038198548529174) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125906229469349) (lf 1117010368419266646) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 16912449614) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 129749620555803) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 91267384672294) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 130855843250264) (lf 13356032135)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 828747552983023628) (lf 51133264076869) (lf 51133264076869)) (node (lf 909417) (lf 1071971069651173384) (lf 909417) (lf 909417))) (node (node (lf 1220629) (lf 136352529449080) (lf 1220629) (lf 1220629)) (node (lf 1116994424628740264) (lf 1144013272942362676) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 104576584825608356753915930) (lf 1130494776001740822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305946681) (lf 891790797451083790) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 253979) (lf 16912449603) (lf 253979) (lf 253979)) (node (lf 97926681115943859833552900) (lf 12080234548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 107762542116932) (lf 15101321425) (lf 15101321425)) (node (lf 3285391) (lf 1062931983351250966) (lf 3285391) (lf 3285391))) (node (node (lf 100616656707719) (lf 94569275555868) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 138004279509096) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 1098992670636671032) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 1098979471933505592) (lf 155655)) (node (lf 6715398561535624495238) (lf 918828892453175324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 9372062992111659581512) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121032777) (lf 1130537662727225452) (lf 8121032777) (lf 8121032777))) (node (node (lf 13490004103) (lf 3342711) (lf 1071984268622545000) (lf 13490004103)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 114359612309516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 1062924286098604040) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190509573) (lf 1409091) (lf 46731190509573) (lf 46731190509573)) (node (lf 516147) (lf 1135007173199233078) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 137998776336406) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 1044949472289554446) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 138550545711156) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821457) (lf 1062957274601717828) (lf 17248821457) (lf 17248821457)) (node (lf 3449251) (lf 828752497295687716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1044949475913433156) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 109961632350236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 9298276029010826690656) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 1152998479547695112) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3473791) (lf 140753058463832) (lf 1155085)) (node (lf 101716973625493) (lf 12080971828) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 1130485979371716622) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 936831195260567564) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626117) (lf 13087653966) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 1144026467081896012) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 137999715860516) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 140747018780686) (lf 2056435) (lf 2056435))) (node (node (lf 12819095695) (lf 1008918473160097859) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821735768159698950) (lf 139650191573046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1062958374113345606) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 140751448342564) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 9003074065242245660740) (lf 10000375941)) (node (lf 130304812884133) (lf 9371954881531346681884) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 882790748243132424) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 1153003977105915912) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828892453707908) (lf 10603487262) (lf 140753327013996) (lf 918828892453707908)) (node (lf 65424633159703) (lf 16644374648) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060220809414) (lf 1071941932995690510) (lf 122060220809414) (lf 122060220809414)) (node (lf 9298276040563618513108) (lf 114358605496332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 1144014372588208182) (lf 4228309023) (lf 4228309023)) (node (lf 9298167940976408625308) (lf 1130531060959739942) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 8707908119275567382548) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 13690847308) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 138004682899566) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 8707745999584586399782) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 140750776631366) (lf 4764917767)) (node (lf 855780147877691534) (lf 9297969747952281223198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 85221278924808) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291535) (lf 8560172030501967134728) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 122889) (lf 11544101027) (lf 122889) (lf 122889)) (node (lf 171531867463732) (lf 1144031964371599446) (lf 171531867463732) (lf 171531867463732)) (node (lf 12691792317210438565960) (lf 114359612375060) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113039213253971786519593014) (lf 936849887092736014) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10134659209) (lf 14228676692) (lf 10134659209) (lf 10134659209)) (node (lf 1663171) (lf 116559910174798) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 1130534360702631992) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124410592) (lf 1153030366324899862) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747652) (lf 138552693194836) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274535) (lf 138005084799064) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 140748629393446) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1044936276539408440) (lf 1138821)) (node (lf 101716168335525) (lf 1135001674567352348) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153092) (lf 9298113888429124780108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108608430249) (lf 1130537662861443182) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812293645844612) (lf 3219847) (lf 1071986467645800556) (lf 900812293645844612)) (node (lf 64325524299797) (lf 98967590600756) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470319301) (lf 1130531059214909452) (lf 134704470319301) (lf 134704470319301)) (node (lf 1126034063570387122) (lf 1153049057083326472) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10182981059645083369476) (lf 112163273670732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 1409102) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130537656955863062) (lf 1826971) (lf 1826971)) (node (lf 140754200461544) (lf 114358739714062) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10478164998020038606860) (lf 963880282359513160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172896167502018) (lf 9371846808334429126708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 1130537660042870852) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 8707745998485074772004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 114362363592772) (lf 2483101701)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 936826796945555464) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 107213927710748) (lf 140753461166168) (lf 95118293049483)) (node (lf 134702859460773) (lf 1135006073419169844) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 828747553117241358) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 7305793435686459179020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1117010366875762774) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1071946881670430756) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 936839991890591764) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302685) (lf 1135019269370642508) (lf 1302685) (lf 1302685)) (node (lf 1035945575462789314) (lf 7896125297933001785398) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 90167873044516) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 1153055658179723332) (lf 13221666949)) (node (lf 1062952877763674276) (lf 11275583518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920480632667160590) (lf 114359612276744) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301854223) (lf 900827138461597726) (lf 5301854223) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 963880282695057480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060220711062) (lf 140747891392526) (lf 122060220711062) (lf 122060220711062)) (node (lf 9298262528114529304756) (lf 140746884317196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429708439) (lf 1144021519950659638) (lf 14429708439) (lf 14429708439)) (node (lf 12819292319) (lf 14228504660) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 738672808166719510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1315106069256880132) (lf 1117009268907638868) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101460469257547055112) (lf 136353133035596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 13959913590) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 1153030367398641702) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1062958371630317638) (lf 11208302727)) (node (lf 1071961176664227982) (lf 112160789856286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 698136016963354636) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 891787498916200456) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 109962438402120) (lf 1543675923) (lf 1543675923)) (node (lf 12416639145) (lf 112161864384588) (lf 12416639145) (lf 12416639145)) (node (lf 12691900407449987481672) (lf 1130531059751780372) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440393817) (lf 1153022669206519822) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12416376969) (lf 15033172035) (lf 12416376969) (lf 12416376969)) (node (lf 42336097181701) (lf 1144031964774252630) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 891820488761327684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291852512) (lf 1044917583902081046) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1324114369164140578) (lf 1144050657881211000) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1044949476249731208) (lf 138552827412566) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798663) (lf 17180876888) (lf 7986798663) (lf 7986798663)) (node (lf 3326265) (lf 1153029269094957112) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1153055657374416952) (lf 1138823)) (node (lf 128105521160359) (lf 954858788983832604) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601103884) (lf 9150548947436481200212) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136904835670185) (lf 134150821429364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5033287691) (lf 3441021) (lf 140753461969006) (lf 5033287691)) (node (lf 93091568025198314593337364) (lf 116559776645204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1098963530625744908) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 1153052355618258952) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626131) (lf 138550008840259) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 16644407416) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130504672546062372) (lf 2056395) (lf 2056395)) (node (lf 140754200363192) (lf 1098956382189322254) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8117414155484147122316) (lf 1135017070347386952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 140750642700356) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8707755005684329529380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 1071964470836396100) (lf 4630618117)) (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 1130484879457419272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 639585921796259848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 13087506460) (lf 9003074085033454960744) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1116992774421282870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 891797947900542990) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 1153029266142167052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 12081020980) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 140754334023716) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 1153030366190682132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15033680028) (lf 116561319460942) (lf 15033680028) (lf 15033680028)) (node (lf 1035945575395639430) (lf 9150548930943806783542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 1062939679932645412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1062963874557165638) (lf 1006706695)) (node (lf 1062952877763625100) (lf 918828892587393054) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734856) (lf 1044920334828765192) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930401964) (lf 8707610875103090622472) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206178758790) (lf 954849988058832926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855785096552431766) (lf 954875282463555660) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426882133) (lf 738675560972320788) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 936830095883141134) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615985488019) (lf 13690830915) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 16912859260) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 1153061709118554302) (lf 1153022669743390742) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 95119098552453) (lf 1008923970718318659) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 14362001486) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 17181925584) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 140751448358950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 140750776877126) (lf 13355835527)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369477) (lf 738675560435449868) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144045712696983726) (lf 114358336815112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 116561320149076) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280873) (lf 954862088592457780) (lf 136901614280873) (lf 136901614280873)) (node (lf 778323) (lf 1130537656821645332) (lf 778323) (lf 778323)) (node (lf 66528440164409) (lf 8560172033800502018062) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1515657) (lf 16644595832) (lf 1515657) (lf 1515657)) (node (lf 97926090784102505085681668) (lf 7896026217641687826484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818520) (lf 114362363633732) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195139) (lf 8707908120375079010326) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 86871887822876) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295691) (lf 139653010145376) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 114361558040632) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 8560181070686570725444) (lf 1204363)) (node (lf 128104447385737) (lf 7527091322972686172188) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 9298276022413756923988) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 7231754255613330292744) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 3359103) (lf 1062977062656868440) (lf 11476787339)) (node (lf 99517816152213) (lf 1425576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 140747891376140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300533) (lf 936826797213990924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14295474325) (lf 1425571) (lf 14295474325) (lf 14295474325)) (node (lf 2056383) (lf 954873083708735560) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1062927585304739854) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 954875276826345539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47834057990151) (lf 117659958689846) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 108862053744710) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 1062963872275464228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 8707908145663846449220) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1008892084881047580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 8559955857719852957704) (lf 8389501029) (lf 8389501029))) (node (node (lf 918820095354028164) (lf 954870333855924252) (lf 1153055660595642472) (lf 918820095354028164)) (node (lf 1499191) (lf 1376334) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 85221681332238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 114358605250572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777044239291965458) (lf 13087719478) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16980091053) (lf 100067235708982) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131196) (lf 114359142367252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 417827) (lf 136352529055822) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 138004280246376) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 828753596807315494) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3228003) (lf 140751448621126) (lf 1543626759)) (node (lf 105015105872015) (lf 95668115456030) (lf 105015105872015) (lf 105015105872015)) (node (lf 15034097864) (lf 1071941932593037320) (lf 15034097864) (lf 15034097864)) (node (lf 8523735147) (lf 1153022668803866632) (lf 8523735147) (lf 8523735147))) (node (node (lf 95668115988614) (lf 1116999920575774750) (lf 95668115988614) (lf 95668115988614)) (node (lf 171527639580724) (lf 1117009267095699540) (lf 171527639580724) (lf 171527639580724)) (node (lf 53332287332425) (lf 882790749048438804) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 738668410120208398) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 639043) (lf 118209782210711) (lf 118209782210711)) (node (lf 614467) (lf 1117002670428586056) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 138001058037816) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002361) (lf 8707745990788493377558) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125905424130181) (lf 1135024762163740739) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035269) (lf 17046683726) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 129752774836312) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 140748629147686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3162487) (lf 134154378182744) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 9150503881753393463326) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 882790748511567884) (lf 64327403610181) (lf 64327403610181)) (node (lf 893033) (lf 1098992667415445512) (lf 893033) (lf 893033))) (node (node (lf 29139004465171) (lf 11678351523) (lf 29139004465171) (lf 29139004465171)) (node (lf 516157) (lf 12215222326) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130504671606538262) (lf 1827037) (lf 1827037)) (node (lf 66527500640313) (lf 8560181040999756775438) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286299) (lf 16913031292) (lf 1286299) (lf 1286299)) (node (lf 117111747322053) (lf 116560312827956) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821471) (lf 107760394633284) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 140747555651606) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 11275567132) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 7896161336625625464904) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 140754334580840) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 114361558286392) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 101162989322296) (lf 548871)) (node (lf 8486285992611741450374) (lf 954857689472204828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 9372081006510169096264) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 129752774918252) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11342520453) (lf 3424633) (lf 1099005866386817128) (lf 11342520453)) (node (lf 31339638464533) (lf 9371909846634584522782) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 85221547114508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 140746615881736) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 1597612) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 1144014372453990454) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 141303956283577) (lf 1062963870799069198) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478020865789331144716) (lf 918844288233209928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377247941) (lf 139650057355316) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 1130533261996294212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3482023) (lf 936856485638996004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1062963874422947908) (lf 1089541)) (node (lf 8560118005452542083208) (lf 112160655638556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960662733) (lf 9372081019704308629600) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960523) (lf 6051171642093026263048) (lf 7449960523) (lf 7449960523))) (node (node (lf 1946263563) (lf 3506559) (lf 1099008059235991640) (lf 1946263563)) (node (lf 134702591025317) (lf 900818892795478068) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 738675560569667598) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641320661) (lf 936838891842076684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670533) (lf 138550143057987) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 136350985551950) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1044925283906158628) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 936831195797438484) (lf 2056427) (lf 2056427))) (node (node (lf 14966579343) (lf 1008918479804039244) (lf 14966579343) (lf 14966579343)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (node (lf 3211543) (lf 1062939679261392932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 1062957272118689860) (lf 11074117765)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 1130511267736879112) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 7305649318299359805448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 10940039198) (lf 140753461231726) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 16912810108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 1130534357884059662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 140751448145932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642899) (lf 1116999922186387510) (lf 14429642899) (lf 14429642899)) (node (lf 8523341879) (lf 13423198280) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1062940781927301158) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 1062930883839623188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 1008922871206674499) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 116561923440716) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 134154378502260) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1153029267886997542) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 1044943973120802886) (lf 4765048839)) (node (lf 1071961176664260774) (lf 100066161770526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 137997837058056) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 8707745983091911983112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 106505) (lf 13087654056) (lf 106505) (lf 106505)) (node (lf 101717107974313) (lf 1135043456814514296) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691900407449987498068) (lf 138002669142036) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113038991888536552793096246) (lf 828740402667782158) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416376981) (lf 14362001475) (lf 12416376981) (lf 12416376981)) (node (lf 1728707) (lf 117659421818958) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1130537659237564472) (lf 17114587295) (lf 17114587295)) (node (lf 141304291885304) (lf 114359276339222) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8412526040113556504708) (lf 1144037459110920259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 139652204838996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986864231) (lf 10402840664) (lf 7986864231) (lf 7986864231)) (node (lf 3211577) (lf 936856486981173304) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1153049060304551992) (lf 1204357)) (node (lf 92919941079177) (lf 1144008873822109724) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052438445024641036) (lf 9371900864724097204300) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835899593) (lf 130852286546030) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3375485) (lf 1099008065410072684) (lf 1138699)) (node (lf 64324987297813) (lf 100067102228534) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 13087637582) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 14228488276) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 137998776582166) (lf 1728715) (lf 1728715)) (node (lf 1153058410180968632) (lf 140751448162318) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312397) (lf 963880284506996808) (lf 10537312397) (lf 10537312397)) (node (lf 7822338331541218279556) (lf 1116991671688085556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 138001863589956) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 1153029267752779812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 140751448604740) (lf 4630585349)) (node (lf 1342130965958639626) (lf 123155772080156) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 121509793800333) (lf 698136016694919176) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 639585919782993928) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 10469269532) (lf 134148338384984) (lf 112710479093899)) (node (lf 134702322458773) (lf 12215189558) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1130504671069667342) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 936856484028383244) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 1144031964640034902) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1130534359360454692) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 936849887495389204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15100797085) (lf 1144026463994478659) (lf 15100797085) (lf 15100797085)) (node (lf 963880284776317062) (lf 9150503894947532996662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1597603) (lf 108862053990470) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 140748494929956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 140750642659396) (lf 13221798021)) (node (lf 1062944631225090188) (lf 918826693564137502) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339945998) (lf 138002669043720) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413930598604) (lf 1153011673687425032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43432789794823) (lf 918841536971112478) (lf 43432789794823) (lf 43432789794823)) (node (lf 855785096552530086) (lf 1117002670025932872) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917328870719638) (lf 140754333843470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040562678857908) (lf 1062926485793112076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 14362722390) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 91269867946022) (lf 6510338079) (lf 6510338079)) (node (lf 141304358887647) (lf 738672810179985430) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348927598900822020) (lf 1135023662652096579) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532535098123534344) (lf 138552156323916) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241445) (lf 13959651446) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 114360350081062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 1153051260267364422) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 10603839518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 698139315498287116) (lf 16309182611) (lf 16309182611)) (node (lf 131407344877742) (lf 8560181037701221892104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 109964250382408) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 12081004596) (lf 136901614297257) (lf 136901614297257)) (node (lf 778333) (lf 1062934734143586324) (lf 778333) (lf 778333)) (node (lf 66528440393785) (lf 7305793436785970806798) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1220745) (lf 15033983072) (lf 1220745) (lf 1220745)) (node (lf 55531042086981) (lf 1144050656471924856) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1130512371275055172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304157634784) (lf 1062931982679998486) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1324114368157466630) (lf 1144052852273938499) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 17181925464) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 936857586492817464) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 140749837353016) (lf 1204359)) (node (lf 128104447402121) (lf 1135002774078980124) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 9298122900026426048596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 140754334679156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9597722763) (lf 3473789) (lf 134154378199156) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 117659288272982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 1130537656284774412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867093) (lf 1153055654153191432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283283) (lf 138551552737404) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 16912842876) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 882795697320525860) (lf 1663131) (lf 1663131)) (node (lf 1153058410180968632) (lf 78073245138958) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302559) (lf 1144024264971190339) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 140754334285892) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1153030367264423972) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 1098986069003272260) (lf 2483200005)) (node (lf 11745452171) (lf 7822338307344378200092) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 698140414741495816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1152999579059339272) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 900827138327379996) (lf 1062977063327989864) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 1144014372185554998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003799) (lf 1130512367651176462) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205973) (lf 936857583540027404) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47832446984199) (lf 1008913530995081268) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058205) (lf 954862088726675508) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1130504672680280102) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653533) (lf 114359142121492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 13422411848) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 13959913560) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 1153052357497307172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1071971073811923014) (lf 1543577607)) (node (lf 96218744414351) (lf 1135001674701570078) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 1130531058946473992) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298226494919463764140) (lf 1153012773199069192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 963857187447791646) (lf 86871016292486) (lf 86871016292486)) (node (lf 855784546461073558) (lf 1117004869049188428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 666610818095415310) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532435) (lf 13691805772) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 17047076990) (lf 1597507) (lf 1597507)) (node (lf 8523604047) (lf 1130512370469748792) (lf 8523604047) (lf 8523604047)) (node (lf 1153061709118423230) (lf 936856484699471894) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905692598437) (lf 1008923977362178134) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035271) (lf 15033172046) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 127553751547992) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1062940778773020710) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3391859) (lf 127557308317784) (lf 11208417415)) (node (lf 12148170899) (lf 136350046027806) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 747682759690207244) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449976937) (lf 1044949471886901256) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161436819) (lf 117660831776854) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 1008905284121002036) (lf 16711622837) (lf 16711622837)) (node (lf 778315) (lf 137998642364436) (lf 778315) (lf 778315)) (node (lf 66528306077785) (lf 1153029266276384782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101165137297544) (lf 16912449571) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802136) (lf 138002669535300) (lf 193520556802136) (lf 193520556802136)) (node (lf 3219847) (lf 1044917584841736214) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 9150296715071022415900) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302214667) (lf 138555109113976) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 1130534363923857512) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 1044949475108126776) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 8707755023276515573828) (lf 1335435)) (node (lf 128105521160329) (lf 7896026204447548293148) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 9372062998708729348180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129196200) (lf 7305541231908302716936) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624270987) (lf 3383707) (lf 1071984262045827160) (lf 13624270987)) (node (lf 134702322573477) (lf 109962841096264) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 140754333827084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 639588118806249484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925125) (lf 1425475) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 954875282731991116) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 114360216412196) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 9003083042754686468110) (lf 1007731) (lf 1007731))) (node (node (lf 10551960982613777399822) (lf 954875284275494988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821735768226848834) (lf 123157516910646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 138001997561926) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1071971071530221604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 9003056050843736145988) (lf 10000343173)) (node (lf 95119232770189) (lf 9298113862040845713436) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 8707529810309797806088) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 1008913529384468508) (lf 140753058578536) (lf 918828891447050372)) (node (lf 31339772698647) (lf 14228455508) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1044920335231418382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1044949472155336716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044238822162438) (lf 900819991971561526) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091037) (lf 963870387493060662) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 114360350629926) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 140751448211476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 138546787237955) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 136352864600136) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 129756331991148) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 936856485773213734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 1044943972181147718) (lf 2617368583)) (node (lf 131404458746023) (lf 1116988375703683102) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329734856) (lf 1130534357481406472) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449927759) (lf 7305793433487435923464) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206178758790) (lf 1134993975838007326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1405189058262908980) (lf 1135023665605214292) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526963769429) (lf 1130511268542185492) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975162455) (lf 936839991487938574) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145159) (lf 1597518) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 1144024268192858184) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1130531062167699512) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 1153029266813255702) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 117661971955796) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 138004547862616) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 8707908129171172032550) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3252619) (lf 13959610456) (lf 1122313)) (node (lf 16308920467) (lf 9298077834343338311710) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317522370664) (lf 114358337060872) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46731190509587) (lf 13087654060) (lf 46731190509587) (lf 46731190509587)) (node (lf 499763) (lf 918834391085056054) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1130511268676403222) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 9002902898769591320590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 17046683683) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 117659824472116) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474257) (lf 138001863344196) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 936839992964333604) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 810742501396086812) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 9150548940839411433544) (lf 15772246155) (lf 15772246155)) (node (lf 1071984270166769830) (lf 1071986464089030764) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3342661) (lf 140751448506424) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p39895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5292ec5cb0e1218728efc1b723bd496e36282790cb149660dc924ea4af1f5c92ac1b903dd494e0dc925183de481c040524f8bca018c0f843ad86c60eb2926c1b901da0afc925c1f1249304fc923c7d5248b21b43d442bb80ea0ec215bc2bb061e0ada8a1c07b22851b3e0a6856509911b2608e853d0935196636785970d91195632c85950ca9490e34c869b17c949062f18606a47f176c0f3523d891e146291dc0970175082e1a68351041548e61b085db03ce04540948025015e0e528edc28923b548de1a582cc8b5b16b40124ff7a45e3fdc91b90769fef48bc7fb52378df6421a91ad07b20ee19dc83c52338fe621aa918c5d3224507360db8033039948be917907d0df23fd2917c6fd0dee3fea916cf070cfa3c12915c097017d48a6330907aa44f0364119809704a548961b085310a660e52911c63f2125488645187e391121f8a90fc24d04aa08cc05e521d812e02f290dc18302fa02f290cc4670d19485e4018879911a21e290ac09701ad484e0e182330049484616081f0a15f00642d850138be20e861ad83a0a00f404c37c86f7200d404e80986fd215d483e1ad8067074548363e5887b90da21ea905c2750655400637786ed200148260e085fb0b61481e339878ca40b0c4c28c5203911a1e3a900c67310c547fe400888b0f1947f600b917ea3f7359c1438cf4a3f312148fbc8951053222441451f580860e4a448c5f30c3107460db913903a1221e44887838f0621342b847858f0a221a8f9c5210e5547c61ac8376a3df0d6c1cf51ed911620028f5c2c1156147a60db81cca3cf099433751e58be6185a8f0c72523c1478e3378231065547863438518a3bf0a1c2dd8037039d47762dc83c50c0d476e0dc8063057e07bc8ecc2e10fa2222c3f251d78d821cfa8eac3f10a3e103a062c14d0aca06aa060c0c1001a03128e9c53906fa10da8e8c7230ac61d5a8e7c6bd0d5616c220ac71d0daa1d1a208c41109e610528e6c7210a761acc3a151cb897e472641887be8e8314fc3a051c7837e01042ec82a7043207928e2c04d071d470e00e80170aca035a3bbc78f0eeb00243bb8774a38318bc20051bf8e461d5c283868ca37b15cc3a691bb913a212a8dcc3530eb546de2e6838ca36b173c108861aa36707041658215041146c62dd81cca35f0bc438a51ad869e1d528d5c2d1099209d4232812aa35312342488518a34f15ac0da51a58af611728d1c5f704111dee04e825701a91dce3f287e90ee61dec43e886723431b9c2c58606a2ff007406b4007800e00048bf519f84fa0caa8cec5390875466e35d8712a33309d416751978b02116c2a081b4a32b46547fa8ff70de23ff28cad19520ee1bd484451958dfa1bcc83f51938f921f9a41bc77b106e13a28c8c36302a60ed289dc17d22751d6e391875aa31f21b43f4518d86c206fc0278024a263119428c4cc7800a000489847a1911a1e82662ccc7198a14628c5c7c910c946262ed804f07211ff642487fca30f17e41da5131821a44c427447c9911a1f228c2c1a301b5460e1eb91818bea45da3e7c0f106551e063c087ce8147060c051517f8b72181c8948378a2fb21b441b517b813e035a89dc519062a06523ddd13b0f7545e61b183aea2ef0d8c1d851758bf217f4133516b86c645aa8b9c29f0bb21a24366517183aa00928b2d1650f75437622587870f811e2e3c587ba8e571c6c395481fa1ba207a8b7c6290cd545b6391820b0bf61d6a8b5c5fd076145a60e0820aa2cf06c40d989f49037206c8b2c89f1095458e089812100494586118826aa2bf14e424c515d86c60ed28add13d0ae545661b191578bfa0ed28aac1c10bfa082a8a9c53308a610da8a8c7610eba2fca8a7c89f10351e8e43687a2a29b14cc21b514b8c9a2c4a898d1310f41452629a8339228f1c843a05145911a1fe28a1c5fd041120be44f882ea2831ec442647878f0e207a3c5c78b227f212c2b9513da1aa213289dc89f111d20c63c28830a2731ff442487cca26f18541f6513589d244ce3fc9131911a20d2897c7e111121eca896c23121f544ae30a87148eab1c8c3aa51298ff22234432512782fe060c06b51258d320cc439651238c521942890c7e11112225288fc23104cd1886118864b03ae093230fc61f0b26188288ec59f0b4a19aa88dc5930b2a19aa88cc7891131445e05291158c6e4422439c78710e5444e44e888ea2231c742ab86610e8d43fe19790fea21f0b5c886c31f04dd442e0e181c5065544261188250a20f1f4444587f6a20b0ff428c51038e420cf43268742a1c71c6c871510180d2023400680d6a1ff1c6c29786990e591ec644987b0a1fb0cd411881d321f610ac12650fb83a643e619a824a8fbf224c3ef50f786ca0d9c28c50f589aa118c24450f388c612fa878c0b703be094a877c0fb0d1e126a876c079076143ae13a90e984620cd419550e782f214bc0c550e584e60b1a871c52f0e5943862eb8392a1bf1f1c339c88b0fa119c6338859d0ce5037606690ce81b7036c00a80dc90b31dcc42c8590a1bb21d445250db86a61d9a86cc0ef0049435e232849aa1ab224c44850d380d2035a867c71d219d434644f87baa19f15640bd866106921d340cf90cd914e1f0e42a87c2913b227c44e50cb814a0942590c30f059d1ede19a824c8f131e243db457781562c822bac54b0ae513be2bb84ef0ae9) (ReplayFast.packedGroup 6 0x3e4410491b31f320f043f78e491efe06e403385f102da05cc7d18f4b1e5612b407682c524954c6602d80ed24914c5e00e80dea4930b1425c9249255146ce7c882091f323e0c8d98f7f0782392495bd2b70be2019c257927ba49a49d28d9cf990fdf08247cd83c1077239248d98f868fd3227c3f7830a894312843f447a98f52128643687908413082493d84a083e71b9c440886d0faa07ca98ad2531f0d49ee03a8edb00de49ea960c6110b61494e2fa92c089430824929817509414c46076847f00720432982c48109d11286104925302d612847bf925300a63d2c7248f910be20d6c7cc84af07462004445878d25c94b9e0158080a4f7039472452539f22494c036806b00a63dfc2f88f831e960d6c9735251895e49421d0c5e9088e0e82929cf9100a649ec03b8f7f1c92058c2f88f2b0056494a980c5a50cdd49ee7c18f9100a63d2c7cc84af24a212847bf525186b64942250c4a11c91499625c82c324c949462f8930506ed1286039927a86ef0afc95442099f360ddc72491a306ee39247cd817502d23e0c7c8820901163d2c2508f99095e01941f08f8724a249d2250c2bd057e1282928d3012629082695b8f8300ca49440468011008600fc7c38f2b262e1ba49888f991efe12bc2fb8209057a4c5298bd251011a00fc79580431f0e0044032835b1f3212bc98b8f7f0be2493298bc5f70412187415e85b30f4949460329250a3470d8c2fa83db076122360e091429107484434187f98dce4b3c3ec44a19efe07048d1449d893a13fc250458b88fe00e427488351072223442487f911060de42c586e6a3eb019c8fa531581da11fc09f84e926271eb43f9883aa6233e0c15f85f100ca0d6c7cc84af0746201443687a9027e03b493a530f82ea3922986c36107254c1694883a2a6031bd47d152f18b2a19ba977c50f0a121312973c2bf1f3212bc98083a2a58b0c7c132525186b6085c7bf81b90be20afc92881f0a56f05a47a5527d86220992928c7d90fe620241d184af1f3146ce2fb821707c24b123d2c03908fe03b41bc813f0fee163644587a486ef3e6c8d9837724fa16343848fa10b7a170c7ce8f8725e24c122c6d27d23660ddc973858d0b124adc7bf805924a14ade2fa8215258e3e1c2df92b71f3949f67c1930525de49f47a552ef86ee46cc7cc92e70b16162402b80810f2a1fcc4428fa30dea12c416186e6a56b16342c49267857e07c28d9d1b3256a499c7c152e186c2012497752cd900e4b3437351f5a53e4a4490851b39f22016c1bb85b30b1201fc07280e71db63a9c04b8f9924ce3e0c9708f7f038217dc10a91b323ea1872970c05b0b1207bc972526786ee3e447cc858b0b124b847d151f587ce3d2c1b08049095e47d4012819701d6499a970c05b253e12b437a88071002212444588830f1a1b9c04082c325c11b9634186e4a42306e4908530b85823e8a984c0e724fa3a9a983c7f908fe223441a84eca60b039c75352ff81da04fa943c19724290dde1bb805700aa039c7a58edb25f23a9a1bbd2871f220ddc973c5f506c64b9a957c1a301ad0dde04092871f221e3c44687f90bea0d8c7cc8377255d4bee2d085a300494a1e02d8fa325f63dfc9818f4b250e4bfa0f7c1b903de1e4a97fc05b25fe0202981c35b058a498c980d2a925234a4440352ff9f461e543f9880925aa3e6297dcfa30382016c6908d1f01ca039c76d8ea7012e4bec400888b0f1a4bf4013802f00563e1c795836124d60094217841f01e614640d391f4a5fb016c04052fb86b6498c7a592f98346485297bc05901014bd63fc888d25e71e3c04052f186c6172402483d325df10c41c852ed81ce3a9c017802b1f0e3cac975c43124d54ba6217841f0a314b062e692c0a5cf00bc95752e582e202040158f2aa5c7470c28c52e1a50e3d2a96fc5f125bb016492952db812e03621bbc02f06b2039c753837706f2100c23f8f2b24d70114072926b1db54b660d380d6a5af059c79552d580b64a7a969c7310ecd4b461e9861aa59f1fcc442485b911a216c2c852cd9092220a965c1c1041121f6445887ca5933e843828fa4a58f17d41e992c58b9a187295bc5c9256d4b0e0dc8059242317bc90852b98c52194a942d2b9250a1cc4124824124b6436c19552c187a6185a95fc359005e0de295ec6290cdd4aee2f9866ea5734a14398823121f6196295bc2150c314a06940864ea56b1c2c7d252b38f621ef2958c23906554abe7c383d30761480e90187f8a55b00bc93f52ab837217bc16281f0a55306e42f881f0a54f17dc8d952a5900e07be94881eea5470bc457152a184c23e7a94fc35b0bda12b41d1529d809a05da94dc6830dcd496615f86f90516476492c52998bca0afc37e925924024a3a94bc88b252b1e340405293a28a200a948c8490fad4a3e2da8606a51b4a24303528b8c0e0e84944d1ed10c54a1e01581631e554a1639892838ca24a062d286c4a4ff0d642e1847d06f149f60728edb034647d293dc0e51db547d607292151db513361b183d523e9132e2658507099949e603d916aa4ef1194264527582de3caa939c47f06f149c61ac8065077612e4932d26324ca04fa870c36121c149be02b813f00060202936c04524d7063c90e5269858a4962933c35b074604ec932d2451009498e2f684b907454986920805b10d2497e04082d590921e4a169c2d3062e)) (q (ReplayFast.packedGroup 6 0x450e1b091b6a20717dc8da477b80e61dea07cc18101f11a36392868c847b070c11e47538e461d4a3abc7230ead1d663918758840f0704103440186ca10020cac17d0329079e0df81e683cb06fc0f241e3837e078a102c1c104090e3e1b0838e872b0d841ca46358e4e18d239fc7210e7d1cf6390873c8e771c8439d43b386c60eca140c1c5050111c61b38470835705fc0d547438e421d0a871c33321c50e461b08390871b0d841c64fa580ee4a9a7cfc34f23a13e6603d91549f230d848c44f878a7e440a7c1c42507213dfe18f8319059d3d2e0ae81f501b50e7e2f1835b251a0e7a795c465098907ce0f7816903e53b6e0a180248b170f147d242558eda1acc3b541f18bca06e47cf81f083e707bc0f9806d1e9609540328f910bfa162c8bb45df8f4204322c5cf4b04aa01947c881ef07aa3e1c7cc83b703e6017476d85fd230e3e0c03681c10116177c950820684ab461c0f781f300da3cac2c585fd2635093e127831104a9347e1ea917683e7461c0f9486b80c606e497f9247249d1f661e28d1e875f01bc1b184a3075d07ce0f78f4b1efe018c0f985e51f063e64995927a8b173e647a58f2b03de07cc7c186fd0b163dfc0dc85e5057e493c3ec87f3107621ac8ee86071f0e16cc2668473265613a22c5c58b03de45ac7954fa380de45da2c5cf2b03de022c1ea81c11e5607bc7c3835922860af40f98f831f323d2c37e8fa30bc212c42c592748bbf07cc37e81ef0bbe3e9493a52738072347a938c06f24cf17e48bb516b80de45aa932c6290c9d48f62e992e0a1d70d2c87552018fe61f62795c1ef02de3caa8d0c3fd08751eb634184b9058a1eb2795cf2b230f05d40f7515781da49c27cec56323713cae7c881f31f063e641df8f2b22ae3d2c0768f9d1f45455e0b481ee9f4b00e48ee91291a3d1eb609f86e7259e1eb27d0c6f324223e7e90086069f3b0d6c9324ea7a62604fa724c4851a432134413c893104d347e1ac85b924e5221601780809003065c0da47eb86b64c9a079c0f30a311f46249923c86f30d641bc4793837207c23b9c1b90bca499a1c9c339065508260dc92a5074107be72481f31f320f2c10484a307263e443b987eb262a1f447bf87931e96455c0f985e503dd1e4e0f984a307263e443e88f7f262a0f2c97281f30f2621243eb92691f451f460f983cb0382450c7d282bd0fa23d2c3f987950f5a49ba3f5c7731c923e6410484a303e6180411287eb1e960e4c7c8807b26111fae0f983cb00ae1fac973808110023caa3f5c4a307263e4403d81f30796348468f87950fe620ec43587d122aa3e8c2f086f10c0e4a3c27485b30b6e3e742398f9e8fa3221443581f3057a3e8c2f086f123411dce7248f990412128c1c98f9103e60f2c3008f8304563e8c3e8888d1efe4c2c3b947d19f061f440a98f4a8ee71bf42f0877305c51f460f983cb00ae1fac7bf81b90bca4c2c94c81f11f3a1f4497692968fd7015c25183931f2207cc1e581c122860af47538f2b0fd60204400c801005e3e1a3f5c2bd03e61bf43c988490fd60b8a753c05725ce1ea497f439383e60f2c1ad85e300b60e4c1d143b58b6e1bdc920420983e639247cc83cb26523a9c7d0931504123d2c7d28f7f076a1f44445878d22af4b9c96b4fa583824c3a104d31503e60f2c7d28f7f076a08243e843b583e617941b19321264a0ed27d2c1f30382450c7d186f109624a8a7d0d32906c607cc300915704493e7e7d08fa50e0e4a12753d32903e639247cc86011f064c8c1f691871d4e3e7c7a54ea786c63a9c7bf915780f6455a753c1f307964a647ce80e725d63a9a8c3d32902ee3e7e03c836303e619ec8c38f9ea6473e6472481f30c0208ac994836307962b349958f4b00f2058c1d98f2b0bfa00ac7bf805926454cae2588fa2a65339247cc8f9100b607cc1e58393253e3e8a993c4af07454c962fe92551efd4c8e1b181f301021e4c42487d70cf64c847cf85f907654c860f9807b25c63dfa98ac059262a07047bf531580b2015c7bf8f4b261f0b2c8a152e38bca4952935c07522b948ce24387838f06209a876c62b0a313e6e03d9158900301341b081c11a42347c07280e71db63a9c039809724d60094217841f01e64b8a3f7c6290e62193a1d8d2330f290e4e0f983c310020826445878d01024bb433e8f9c83e71fbc10483b71f3617d41b190ed261e018c1c98f9b07623e8c2f781b9058a1c247d086830dd23e6425881f287633e6c3f785f506c608241db93150762392298acf9b0fde08247cc83c726294c7e3ec85910fe6218298ec5f526370d8c98f50eda1da3d2a987cf9b0fde17d41b18209076e4c3c7bf524d80c64932441c53909350e4e3f78f9b0bea08241db836307260ec603783b087274c6c7bf8f830fde0d8c10483b71f36392402c931d001601e47a582bf1f4617bc7cc84b1078e220c9268f871f423cac2e6849507254c7e1db83b0910701642f786ef11054c763f78209076e46047cd531b9f361fbc2fa836304120edc987c07b076146f62a691bca593124c0bb52b7a5e2186a3f7cf9104121fbc7cc83c1261d1fbe3f78f911f3608247cc83c11c923e0c96485f7256e3dfa964c2091f320ee47c38f9b076e0f047248f830dd24c6c7bf80670be23e8c25682c124221f643f988850dce1a0c964531b8b9a492e10b861aa3670b048ec92108fdf) (q (ReplayFast.packedGroup 6 0x84c10785e3077e40447da83a30dfa16ec99d514b895e017401e85f1229642dc99b880924020ddc9995337895e0e8c1dc9287a122411c2e6886ca29717c41df8772875f0edc7bd84af1e3a01741d790b70bc60e8c401914521220f7c82387f526850ebe1f19090827f07c4767803d1ef642a4034813f011a0edc1d7914b1fc50ebe03481f11d9e00f409f809703820ebc83683630bfa22340128207069609ec0ba82d0875f01a409f8f4f218207c4767803d011a0edc04b8f7b215238247038065095e17a41d18803228a4d3485b83e126aa17dc8238fb5040e171c01d91f104ae100c05f921d0676093209fc1f11d9e3dec85483af1f6a04fc1db92871fc6084c10b9011216e1bf42dd933720da019425785e307464cee9449240a50f0edc8a5d35700c612bc2f88773a2960e8a09fd0a903e23b3c9998069007a025c7bd87730dd21bf437d90b72186085c2e58fe300c60afc0f587d5248a185c2d085a30bea009483680eb095e04fa3b9c03d1ef60ebc3b987e70fca1f24339933b250e42dc10b8fe300c607aa943d2871f694cee03482bd057e3f8c948932b251b4d3485b47739f6a1dcc15e928d057e42dc10b8fe2a51b0b64034860104464cac9a65287a3be4d0a3b9c2e1050e4d0a1d7c09700d20864107821d20223f8c85b80630bca1dcc15f86fd0faa19cc922886323ba411c8c680eb250e04e20f8cf7b2152038c78e928d26b207c4823804302ea05bc8088f4701da00c41d78fb5050e07243e587a3021a11cc240930d0bae430a1d7c16f1e8e05d4808820f043a3f8c85b85e5267649341d7906c83e34d640348035268205d40b790111e8e11fc9ad8fb5041e08747f181f1216d4d6e2e391e922720de29acc069014a02340218041208e093c5499341878a0ee48489341216d4d5e99b906ca51b42a47bd80e31e3a01a4045928ca69b19ec860528d876e42441ec934d07c605bc8369047216e3d1c03284af006a178c94687d8a6ab17dc2e79353a596081c0f290eb03c54d462ed81e4a69f0c64128534d80860f7c046534b8bb6078a8d1c06f23454d263f584af106f20dc402533587aa4cd29a3d26721814d1601c835901da4004988534382de3d1a9a0d18320d94cfe3d187caa67b0b6416982bf15654cee2f8817502d205bc8088f7b252e3d1a0f8c063057e07c299cc58508b94cde1ec9090a66b411c8548f1d00be17940ba90110dfa07c42c582bf1e8e05947bd533382ea4042998c78f0f9247a221fc05925cd10e621c8501087d4cbe2f88067265b19cc92a532b84c217ec8b44f4f84c244927a6cf4d095e3d3a3f5c0650fd54ca635285b0a64f1a0c93f86e710861fea992c57126471f74426532184ea0ac298ac27d23694c4e11c85b0a61f03e4012530b89621b9a984c49507294a2e2f185b925154c1e2ce864ea60717cc976c5c90c314bae23f84e8a5cb0d3c19552e18a6a1cea96bc5f922b94b560318772a59f4c1c3fa52b58a621262954c533086907c62dc86fd03e1045e08b80f8a54f16dc37c8606a54b170c1bc52a3861a0b5a950c043253317341c84f4f89723eb27a6cf4d095a3d3a94bc4af24994a4e5b3813516794a4610b806d01194a3694983a2a50b12642878436a50717c4926527b85e20b4a93ac391071e175c24d5273892a4382931c06f22f149860378fa0a4a317cc30d524f8ace06aa924c0ed10fd34761fe80a29a37346c68e8518a21f0d2c887523f8b92186a91cd2912389404e2f8914b2025475e2e98390a36317cc30f861b0ec2446a8b6c5f322dd452e404920124a944962fd8206a0031e8c00443b38bfa0eca7d0c5f507653e0e37e858a913f0f0c9304893837e48e2445c75f229522262f28fa0841317a4104488180b246ca43fc067249121de033925090eb07048b6486d86c23e0a1dac3bf0769218602c925490bf018c95a485d80ce4c0a42ac35b24c50dde033837690a71bac8004849836e46c2423c72123ad10562a98414831705e40c5419982f606620cfc17b033d072e0db81ca839306dc0e441cf836e073a0c6c1790319061e0bc8186831305e40c4437386b20dca1bac35906e90dee1ac837a834305ec0d0419d82f606720cdc17b033507ae0dc81ea87470d6c1d141ed837207b23a4c71d0e911d2e38e874a8e8f1c743a348458e364492396c71b0e590e961ad83a48e5f1c6c397474d8e3a1d323fac3c524e51f163fa87c48f731fd43dc479d8fea1e723f8c8550fe1208642a8852902f215441047f390aa205a3bfc7f30efd1fb63f987ec8f2b1fcc3ca477d90921df241cc8491071201e42488068f5721243d5481590ea2052405c87510151e6e43a879a8fc322243f0468591261a123eec8930fb90c2e449830a9027224c409480d913e2032421c86d11011f6e43f87da8ef321fc3bc477191161dc2342c8770d09164643085909083217c2c8483f90ba164227dc84709f520f642084fa901f210c27d480d907a13ea3f8c84509f51f7641f84fa87f3203c1fc47db901a0fe2185c7f1061508be3ee822e8ef31f6c11740098ef200223b8c77100111df63be80088eff1dfc00452198e62174494143a18bf20eb2030c0610741471603392a8a3830f0496a42bb86c60aea105c1c1041546de0df923ea36b1c9490c51898b820732809c067202503160bf80c4a30f0d948e047418e421d028aac3612389) (ReplayFast.packedGroup 6 0x4bd409f8e9107a24ed23c8c0f1050107c685b80ef20da43042fc8f1d00ea4c6c8ae92df1f6a04fc74890a903e2411c01785b901021e3c3c882d5228a45f4434927f06f2430c23985d9055e382437486fd0d96404486285a50d0e059c335874f0991382696f8fb5055e42dc86085f91e3a01d498d84e90c0e17947f18261041a3e649c9901083e33c7403a81f081df3c7409f8e91274200a47678097005e411c1b0802b1e8e009c85b83c30bc64b7c7da81bf218238241d1880510124914900879525c63f8c039932b004a0af4077926f1ef5382609f8e91274200a4767802b1e8e00bc823802725be3ed478e90c11c12381c9d9807126ca3dea9d9c0970bb60d840df802501e204440f38243047e0cac13180d8a74304fc74890b70786178c9cd878d23da4e849d9532b80e64caa9d9d0b7027e3a441e1939b0f1a19cc7bd93b325c63f8a98bc1a3262d4ed69da9046a62f01c498b8160a7673c748608261230a3c729cdc13f01023a4296fc4e91e3a04fc0e392df00e6089296fc13f1d224b7c09f81c709d23c748608097044a098406c5257a65609840ae80de89d3430478e925725ea04fc74884e91f6a00b47a78fe300b242449b183d1216e411c97187d30f924e2296fc0e71d9d495e83690c11e3a495c09f8e9109d23ed401692dea6f717cc3828618a6cf157c3ab52579e3a430409f8e91076e4bd483683c324ae42da97ac07524cd495e86085f326cd13a6860813f1d22495c27483b724ce41b41e190b70be6173c30d44e989d23d1c9cf90c3027e3a448608f1d1e9e3f8c02c937b20da495c93392f5216e16dc2f290a90dee181c4329145255a4e6c82352f5827e3a441e99047215200bc97a927e89d3495c9bd906d218217e478e915d094604fc7488f4f1fc6016401593b3208e4edc85b90a9010211fc3c8917d09d21ba42e78618a76f04fc74890c11e3a3d3c7f18059276b42a43ecc02b25ce480c3ec53b3a4ae4dec83690c124ce0f4c0f8c1f1216d4dee09f8e9126f63d1c01590c11e3a4b7e7a792df1fc54a9624192a4a6f74edc85b90c124ae04fc7488f1d1e9e3f8c02c804b26f64ed407793bb0f1a4ecc04053bba1823c747a78fe30be204fc748805926594ede09f8e91276e4eec7a3804b273e0a9486181e50b6e176c823802f113e1bdc85453bba1823c747a78fe30be204fc9dd8e90a76f430478e8f4f1fc617c409f8e9120224ed49db8f47277700ac96e53b7a4ae3c7409f8e91273e03bc86186f90b6e227c9d9c02f0052411c76780972319495e8608f1d1e9e3f8c03a906d0be204fc748805900e23dec9d990b707864edc92b53b98f1a47b49d053b7900e4e829dad0c11e3a3d3c7f18f7b202221dc85453b3a1823c747a78fe300ea41b40388f7b0016173c0f28283276640441bb82bf0faa463c17086e911214ece00585cf03ca430417b88909e9f01cc7a753b18bca1bf48ee53af8b4a1b2a980c59f26014eb602381e283930a1c0e4538f8bb64e3a9d5c04b26f54ea63448280a74f4ddc86253a58bb6013c9a953a3840e43ac96553a18fd642a29cfc04b0bb20abc0f2539d80920e3a0f8c1f127370f448485399898645729cbc5bb03994e562ed804f0729461e04d9186847b18c411e5367827e3a441db83bd26ce186a9c9d0c122ba19bc33884a30b4a16547cf9393215213a423986cb0eba1b329c9c6fd21514e462d285950d954e3e027930ca71b02043c787c903994cfe99f81cea51b0f4443650c1a1824a32957c071255d4e2e2e387a4a18304fc748909101ce3b3c9c39047005e3c749b1906d250e430402380451f6a3d1c2e3938b0f4a42a29c5c13f1d2200bc943805b25e9430609f8e912122039c7679387208e00bc78e936320da4a1c02d8081027e3a4484880e71d9e4e1c823802f1e3a4d8c836805b21823824703878f0f1a1f2433993811fc601cc9aa8fb52713171c8f453878b9a0f744365385878242a2939c04d24e521b6024886ca7072054407535584224d529b0c5cd26c14e062f592549e3b04fc74880e51e394dfe251915ca6fb04fc7488027005a00ac7da8f4726f7086c2e79379854a07929b8c28926e14dde2e587050c2d4dd603c9180a6e7171c8f853638bea4d8a9b8c5c5039d4dbe09182b4a6db0fec31a536b84ea0b428c9d19305c14cfe99f810ca6d311fc9ad5287827e3a4494383bd0092411a9b3c5cd208d4d9625790a8a6c70f5c15d536187a60e429afc5fd040d4a1e09f8e91076e0ef4943535d80720a1c0e75359a31e0b929abc063057e1e4a9a6c5d903c9462e01d83bb039e462c920534784ea0d2c168534389fa13229a0c59322ed4cee19a9108a66f048c86b5335828e03e2999c5cf03c545ae01d85c70f4a0a1c0e8515980ce452e2f892548f4b11fc1bc43af878a4d6a09fc169027d07c633d9346827f3dec0f88ecf007a04fc78e805d075e41b403787a5216e0f6c9488fa1011a3f8c251821f20220afc0f587d5248a4bfc9a147a5875e41b403787a50bba45dc1d793568f4b0ebc836806f027e1e94251914b22b23f8a8a5c4a32296498a3d2cf7b0f4a3f8c0b78f47249a4cca8a5c3b726691e961d7906d1ef604fc78e805d2152452c1db83d5208e0d642dc808b111a0af43d29342a2970ebc8b5906c875f3dec09f8f1d00ba07c4767803d215212bc1d7914b1fc601b4948808d216e)))) (q (q (ReplayFast.packedGroup 6 0x14141908513192a0ae424f8c90a8ab039ca2a545b830605fc06fc26101bd50a606b826a9923120c1478af4915b0c9418d88ad15db449c135490b9216013c0218c38921731140208d16915b00cc189832504a219e445648ff8a9e50a247ec05725fd22b6456804318ba145c28685050a26060c0bf80e501be3312456cc910a2e141421e8d8908162bb2019c03306260c9412881810636060ca2d890b11fa099c0e08025115a23fc33c8c9091ff05f447f48ad82fa22b40558c8ea8b700cc189832504a2145c0c0831b0a0a060c21e8361004a070413388fca71b060c0bf80dea3cf0c9418d91e680670c4c19282510066449c9c6490b8302060c485890d0049515e642840b1ae54e36192831b04ca23f29bdc325063619bc48bd12704c900ce28b81810a0a060c0e0802506c210f40198c8f02fa243447fc0ab115900ce282851706c210f4a2b890d006623fc282851706c210f4486803318fa00ec1b18c810b8216642fd83130c7e327448b874326f64ddc10b83b723d230ac3e6805b24bd00ce2e0859906c60d842fd83130a0a00cc2058d6d0cfa360431f8d93122e1d0c9bd9377042e0edc622805b2719515e2cc836128ae24342058d1703c60844a2cc67d1b01515e63a81e3042223fe33e8c8a91fb06040c188ff11fa0092a2ac18302fe039406b8c6c908f14ec19c8846906f12b441b929ea74b17f403d93a4a8a707dc0fc915ca8a3048c1798176a89f0d9c1b184c6a89b174c2e88496a89715940ae84c8a8931c9c3178518a88f070c0e08264a88b153438e81790a461f72a21c4650931510611b826aa87f0d841b28434a87b147c9fa543b8d5a1afc2d854398a9a4314369d1bb0ae11a4636986910e0150de2a4854d17dd50d62cf85930d9550ce1f683e70bea4572862c347218950c68a08570a85f45042b94857819a067c8b284ee8f3b1e7442b542d8bae49cc98680b5032950ae2878509099150a60cf9427a2ca15c2a12c54d0a9e29ea0fdc1fb05a5508e19f873ea30f461c28c53f98a864fe2a10c11b056d507e2ec81e6a83b07dc110541b85da07ec110426d86a64742134c26d063209a2a0cc4631019505e0fa82d2a82b047424c4f7f83ea3dfc13354138abe1d84a08c3530eb1503e06693c2a81b1484422540b88da03e2a04c4ff09914fae9f58894a80f054c16854058692156c3a6538581f64e129d7c5d1275e194aa01c52b0e5d5006186830f27ff07d416753fd8a3a137c2b653fb8bb217543a150c58a9a43129fcc33f228d4fde07d8486a7eb0fc420953f388c6135425f53f18ec64fbe35a873ea7db157c3ad53eb905212229f4c1ff246d4ed62a993b4a773155c9dc53e7913647fa9f2c3310d3e1cb29f1c1d304ee0ac29f0c55f0ebe4f7e1a78756a18715541a486d5218647fa9eec23106a609aa9edc55906924ee29eccf4f05a54f5e0e982b0a7ab17dc30b53d384ea0ad29e4c6b327914f46284843aa79f174c98653cd8ab643629e5c50f08754f2619e8763278f14d439f47f38fe61032910d2210e954f16091849aa2430cc4890872ca7870d142aa81350db2068416393c18fc61efa9dfc5d707214ef644e874ca77711a407c482d8f7220b29dcc6610e994ede86a872ca76b1b543a553b38baa07929d3c11b05694e86398824ca737074c159539388ca131a9c2c68f05694df61f8844ea6cb01cc012424184820cac14090478b2e411a98dc4d909dd4b7e1a4874b219a067a96ec1c704954b46052863704a144868908294903f1d3440f844ea50f0c7c126526f88ca125a930c5270d2e1cb28ffc69721c5475e889872c91471e1445151919052121289ac6e10e9543661a390c58dae1d2a85bd0b7081d430e889874aa183446c92850b7902a1ed23f9c7f3113142a62008518a123125c02691d6a0db174436390478b4a193a808c12d05a13f8e0fa82649f6b1e1c2254f7b80f245e27a3c059078217c404091ff074507362e381cc9e3b11fc01c913506f13b3e2e7804103c53a461ed92609c13173496844e9a6e20a248c941f180764dc489c927e827f0114095817d03261462077d0c11e3a382497a906d09d203bc7a390111ef63b3c0f885f3027e3a44040878d0ce642dc337859505f2185a7a3cf7b1e8e3b3c8608e0903e203bc2f9813f1d2202043c787c926e24e9c8614f7ba1823c7470492f520da04fc9c28e909e8f430478e8e0925ea41b409f8e91270a03bc2748fb5027e3a448608f1d1c124bd483682111fc617c496e8ecfa1823c7470492f520da03bc274813f1d22009c016802f005600a49be8fb5208e3d1c7679011037e08441b08097250e3f8c85488771ef601c486c4e0981de38241ee9090a16f07c478e90c104c2452c7f143938d961b1413a83929c1304fc7489047005e0edc78e8e0920da42dc03980711fc63dec2f893b9232142de8238e0920da04fc748802f076e07c478e90b71f6a171c9c68ecf012e46443c68f1d218a43028c8c3b703e24e6a862d32f01b209847f150b7a08e3824836813f1d2200bc07784e9076e07c4108939b1fc63d2e3c685f12659382607783d7212107c686080ef0be63c7409f8e9100a6015c02c805b1ef63f8c836826123223e62077c4e91e3a430409f8e9101de014c02b805900b63dec7f1906d0bf609847cc8f4b22b903be85b80ef20da07c47a39091218217e478e80752636) (q (ReplayFast.packedGroup 6 0x287e0be817f0369282616682bf15352636800810c926317e495e490988460942472c5fb25791fbe3f788e501c6039461548e58fde07344728c2b18da01d40398071190231dc639890918f6321c1e08876921324246438923895e3d1a484c02b02e231ba472c7ef01ce30bc3f780e718a2039c3f781cd00ea31240398c3d0be206e41ad8071186e014c0058325062605f42868513095e131c4728171186603b401892550fa61f5c3d08775100e029c1d1810b14120edc1dc847304a24f3c62248e581ce1fbc61b84af187a17c462681cd00a60c94189817d06360c8462082cd057e0ddc50f87d70156201c5808bad074609441dc842318891fbe0e6806b00da01bc03488e50fde2424257817502de248c0718cad19524a0c650492398f631dc9418c6e921332040718cb491cb31cc0718ca28fdf321c0718cbc839b32143f781cd0066242c04588e4839b00cc3f78c85121623941898325039a092c0ea8dff03ae06fc2d689230c8a16c41b18219043a083c0e9817d0a1a0c6c190851302fe05a40b7915f152a0b34263898b116e23344988941131a041c09a8cd0839b00cc3f78c85121623940c08183039a06fc020821d004a0d8c54a8908839b31d4491840300661fbc642890b01c631f464581cd1a9d322e8938ca6839b00ec2e39485039931f663a80e300661fbc642890b224e32c465e83c5077232fc8c18cb498eb00cc3f78c85121631f463a8c871916321c63e817502de31ec8b58c6e99170f141dc8c8b2306320264cc4c924c5248e01987ef190a242c472808712452a5664c8a9507760f146ce4c999ada36041df8d7a952b375c6d049238302060c49185990b360092491c0330fde321448588e5064a06041898183152a00942d38923043a51fa491c18303022a5401285a70066194c0c18181152a00941b18dff00661fbc642890b11ca0c94189831b0496083c66a89231ada33a41338d89271a32646584cd5864a0c6c66a83631b420c9418d82671bea4e3465f8c99888e2492491c363064a0c6c97d826712460eec64c52fb9bfe33a6192831b19ab449c13292bc952b00cc1928313037e16a4a3f490b8ba6010c1ef92fa91cb0c94189890b037e092c472490b86260c943f7948b0082092ca43890b007e009c0be8a9518de33746749397078a27ec3e680ab0ffa4dca54ac5130a0a00fc24c8041062605f41908a9513f6041ca2f8a8c921700fc020807f0a0a144c4858cd51a46126423f8a94a91706040c188eb0049522625789c49baf0ee46eb5487a90e322c89380e3197d521e64287ef00660c94189831b0b920f8c30d85f30bee37fc133804104962a2aa42d13923e1520e1789406a57718a495d54818eba1cfa707c3250636383a65cc1bf00820092642cc8501c6449c65c547f8496194aa3ec289151951ee1798220a8f331a43988c60a6f70c4c28286170c364dec11054778d4a1a32a3acdb7078e35caa39c2110c3151c61258654a8df161c0da546d82a605daa35c6611989383e133938c992b00a40178c7c8fdf060c0bf8e0f0fdd2bb6223918318911fbe3f78c2b064a0c6c576938d192951561458b36a6f71c2c384873e8fdf00cc31487ef26f6515461580e328b630ba3f7c7ef1916039c62a54658be619aa707c0d71c1d4dee2f9937aa4af495c1de83c71b39495e6b683c11af51fbe019832503020c4c0c187ef24ae5194a33918d04962182a33c3b724ce519ca34c3cb079235eaa33cc4907763112a32cc4d0fde495c1db83c31b324bd495cc0e51971495e3f78daf079619ec6f04c998cf636a23f7c7ef1932321a430c5d310c132660738c989c2b19ec6e14e0f81ca039c6364daf8cf6317264ccc510fdf00cc19281810626060c3f79455185631142e9918d049630e49cb867b0f923174432862919321bdc6308c690e62194264cc1830302463461c85bb2482312464c8c4c9a9f449c6584c9987a2499a430c42325711fbe70a86f118ca00cc70a86f10dfa00bc3f794650fee19cc33d8d4f10c2326497e8dae993332642fc8e0e9a9f385433d86f10bba178c2f28c991b5d1fbe378867b0f1e45142dc87ee9993016c1d14c998a1a144c0c1915d1a9e13247078c9924ae03846645465805e1fd4a3280e718f551960738c6f02ce020402b8c729c2b16e40c0817d1c2a181c2c58865228a1f24a2a8c2b186600d40e6837924fe30e42398c6100963866157812a9c2b1784a2a8c648fdf00bc95691f1080638542e88e0f0fde3862a31c629241151861b0836307d15176257898e931b06040c1898d131e0092a2cc5d325f5515e2f086f10c0d16b60c081830b5616b297dc423072137fe0c0818325f52a8e1608aa299c312b47a34c91a24e330a58dc3b91bb900ce0198c8f224e038c66148ad8cf637fa019c03306260c9412885170a0a144c45694551922515c0218041007e10f424c8b1b19c235cc1f1945899c3102c58f946101c6449c6504b1b8a261414021803f0932145c21e8041192251742058b1f28c233a458d926719c151860be8a0506260c840838af328bf05d4158545d808611646b94b1b8a2e14141b483b9087a2c6aa2bc033115a5154189832504a232448938c9581c630ba648c5170a0a30ac0218041007e10f433e8c8b19223254a2b8c6f18fa14142898c87093211fc58f4c958be60f8c9bb8c9c992331bc63a8c7d0626) (ReplayFast.packedGroup 6 0x44e48f44c8b87ba516206fc00b039a011c024802701860c9418d80df194e17dc6458ca91a5a09ac1038215196a016c6568ca119620204662878d23da3342650c00b039a01146504cad81ca32b2662ccbf24be1f3265ac0e5196932a600581cd0092495a645c0c3194e17dc00581cd002600cc2e4862919164822653ccc50016073400880130066030c2e48ca70016383c0728ca8998b037c00581cd0092030c019805924ae3314672878d0ce64e0492a85f11b5133960138080998b002c0e6801100261724653c6290be616c4645cc8b0c5233a433540df80160734061807f0066037c0f48931008a01246b98ce5009251d402c8047004e4b9c3c7914503e64e2c6db466d8022004c2e486290b6219b46748c8b8c9e02dc32840df8186002c8c18c8b01be030c2fa800b039a011c02280490066329c10a8c7b1ba532fe2e3935c994f35cc67281f31ab245ac6db4c8b818601fc0198d3f126317d400581cd008e17241eb923f0c2e145e17c822081bf002c98e80c380661fbc06183b7247a51a406f40c38186037e3f7817f01be002c0729215197d037e01988ad1b75030e3f7807f006605f40c180df06c6145c013802f005a00ac63b8d091916030c65e824703dd145e06f87ef0a2e329c6628931194e0d8c63b945b009232c2662c7ef01be145c6538033198a32f470a4cc5998a32c60728cb0997b174c9464ca780663424005921a8a2f037c3f780330a2e002c03a88ad2571145e65380df0a2e24c60198917864a0c6c48b89308a2f039428b4ca781be0d8c3f78c77008e329c03d807f064a0c6c8938d2a994f0d8c63b8047008a01eca2d8ca101ca329c9b48cbc994303946504d2b84d62eb47cc82ed0455331606385178cf6145c28685050a26449c6624cdd82fe4852645cd1719ba175462c824703ce0a9411440df8fde351c06f8027005e34ac01940df80fe00cc0be818301be02f445680bb1916091c3ff8d4f03dd322e2018cd51a11037e023800b01be1f2442480e51915037e979818302fe016c02c80551a76037c65a4d618ba2194a6a7c7811091351e3f780330a2e1434282851301ca19ec6628dc3115a34b600591269a57486c684c42b086235ca677c247018533a6286831b0642144c34687310ead33562dc91f099a3329c0308d2c99870f44a2c4c9187a23212647d15b0e5d32162118f90990317e43374c59808e316263dc5c918e71c2c30c4c13983e19846094c598baa091c0f14b1b801600f40e64a5d80ba4bfa456c42b243504fe223929314b900fe0c081830b4e16a40124033915a36fc0198c5907b236941f18df10bc6377458d8d8518f634ac2e383b7007e1fdc8a291ed10ca1fac9208d090dfa05b46b0403f915a36fc0198c5907b236941f18df11bba2c6c6c28c7b1a56171c01d83b7030205f41bc87a508e633bc01f812b02e60a0c6b086fd231500ce6ee80331b4a016c58d8d8518f634ac01d88ad076e02040198da50f1a47b48e08e0680672c6c6c28c7b1a5600ec45683b7006602046408cef18f634ac4568b1b1b0a171c01d83b70652145c0c0817d0a1a144c3c791450f920de40e78473050604ac09f8c7280673204677836300a601646a38c77008a00ca640cdbf115a0f5c6f88ddd163636141db87d900a601546484c7b98f6002c023803298f72c6c6c288ad076e36fc63d8df107c60f5c62c8da5005e016c6408c85273e08446478080990b36fc4568c7b1be20f8c62c83d71b4a016c1db8cef190a08449738c8f9e96351a642c8ad076e31ec6f88dbf1bba0f5c6d283e318b2016c6408cef1636361423f85cf03ca0a9c6b08e07106f1bd441b4c8198f637c44568dbf1bba0f5c6d283e318b20edc58d8d851c064ab43ff879500b6221263dc1bf163636144568dbf030214342828513030631ec62c83d91bba36946408e03092e11f4642808502ca0094684944f291132166df88ad18f631646ee8c811c061bdc58d8d8507b236942f18c84990322b46df8c7b18b20f646d285e31bba2c6c6c291c71ac21bf46408c858b1633ba640c08b273d31ee58d8d850b7206fc45683b7030205f40c1802f18f636941b180251bba014c3ec8cef01021e3c8a28379255a11cc70c8e0298f7178c58d8d850b7231ec07085e31986016c58d8d85005e22b41db929500b619cc893807324aa351a63dc05b1636361401788ad076e05f40c18c8f01ca330c05e9127080601cc8f88d47265a1fda63ac5c5051e4cfa456c8ad1b0a2c6e6df8c850fdd22b64568b1b00e601b466180e518b12c6e4568b1b18b200bc63d8d4718b2369463a8ddc98f72c6c62c88ad00ea320263ac9231a1201c46404b1b963622b4192850d0636144c034806f00d609946d28d091bba131c2578b5a96372c6c62c83c71bb92c6e456806f16363692456c03318f637c463a8da524ce22b265cd0df23d132160248425243531d663d8df11b7e328c2128d8507760e5c192831302fa14342898183190a316401e80bb1bba05a41268d09098e517463a4ca3864a0c4c0be8183017a0304023824c98f731ec62c8c85a24e32060728cc298f731ec0198c7d807a023263dc325062605f40c1821d039a093401e80ba98ef06040c181c100f6009263ac181030632e2639c00b006531be152849a98db156c0cf4c379b864e0469f4c2b8a5e0ccc3974bad80f64d7a54dc52f0e5d))) (q (ReplayFast.packedGroup 6 0x4a40ca53098cd216c297ec467092d4bee11a936ca5e7438c07d868f09394b7e2a092dea5c7199c9b652df867602e40b88194a59f0cec05c9108a5730d3419552ad846a18d2952c1350aaa0672950c50f08694a5631f9402a527048c24e528b84ea052c168528784621eda940c37d0939497e2d88201059d493e18f8252a497046c19b8194a40b074c11551e7846209328dec71d2379383e29f8e0e98c30eec6304c3387c630ca42bc54b10ad476e1e092fc8fb30f143ec43af80760eba8c5c5c72315472e1e292cea36f0eec9454893809a224a6d2c5d71b49353e2a48d4e924b16dc49249178b8a245a8a5c34f280d44d6041941aa20f1194a0a50f38ab64b7a857c337274d1e9619a939a887f0f2c21f41c9806e072238fc0390f49017e02f92548d0b1c7c342422f837608ba3bcc1bb0ef11f6e1ae87da87f30d741fc4ddd8ab637726d7c3471b5d345e19c8d1699a30ccc66850138a4e4f92704c5f51c11401e1e392aca00b00e4952485580ca2152632d0070dd61bcc3789004987b175463242a1854230f261bc5d7186d31de1b18c76a003013c9a54fe38a86508a767c21d1d9d3d2e1f092a0876701ec1d94e19809e46da70ac72102fa0cfc3a186470c82146423585b09c1f1c842118417240a451a701c34921a2380a703d3db237615d2701c55b033a04b42644dff86a619a40fc911e9beb147c2b94df19f2248f41254127824e06526eec3490e95375e199852f0f6243540c5938521c5371e19c81230d820ad26dfc1f5246d36be2a991349b53157c9ef4da5871a1504a164c958a5a32526d0c6bb093536662a48c898a4615c2643cc89190e14626c4d1cb0339361618c830d049926362b383550eb60bc40a593d9191502460488031131936062b88d59a3761d2a6a7c4d121e5351e1a58fe29a7f159c1aa87569a770fc429284fa9a5b13f42838d2b8d764f12693c14b069a0b3268bc6b50e79342618f830f03a60932677c26704d6025c9b24ce9866a4a1c1594ce5866a0bd40e9928727353346297818c997b0d4c5a34cb18c9a1d0264ac0ab0319322e1aa924e98cb011c12381e6885b1074216851898c300bc2dc85e30102227c3c7878d228a47b41bc84d5199131760d2835301b531562ac90dd0335310601685bb113d30f607893a8987301649714c37809a4c22619c5f7249530be3148aed8bf219aa498c5d1250124962f086eb0c0d245e14781ce91cb002c8bb48ad86fa0fb2336c8cd019a2622104c6f70c0d07be359873e8187108c327403f818607bc6268c37018607bc62887ef00660c9418d8c95007e0994135820918aa19b4624836318ee32f40138045008e3114a338c3326d230e2336c0c303de082462a803318a21fbc1df85e3115a01246454209806630dc192831b007e09ac3148265192a030c0f787ef085631442e48cb1270e460c3278c39188a312401d83b926b611f4a3c403f992a30dc06181ef0fde00cc01f82090bee32c4472866d115923962fb8207042a31043f79387188a30e40e08c2f18a206040c18c5d15da31a44728c49077224948b58025008a30ca472cc41270e31142fb8c5106261414190851306c631dc1eb804526ee30cc24c82b118c211fca2a4209818607bc62a8daf007e2394019403f992a030c0f78c37185e31440198c3d00be00fc624914b0fae201c1048c55077e4a7c6324209818607bc0198c51192a30dc6178c3d00be00fc62487ef270e31141dc82092576317201fc7ef0856245c62e867b18aa0f5c1b18181030617242fa8931007e009432781bf26f532563f78033001622b261bc7ef0066449c00588ad018607bc6264b1b9b3235cc1dc8db683df30dc0e68b1b006632540f783b7243610c420188ad1ae632840f94c37810a07be3f78b1b006622b464a923d186e37fc029806f00da07cc6688a950be607ba668d21b080632846b94c3780662c6c91e8c95115a30dc672808d19a20d8c63b81750445334690d80330806325454a8cd11a4e3604650c5c71941339658d921b0066060c0be80bb0c8a22b4029806d00d2479c0f74c379636486c019818302fa02ec325861b010600cc58d88ad2436060c0be80bb0c96185c7d1861b043e4a44672870502fe0604289850d098a0c6c19082cf02c21ba40198c95186d33960be850d0a0a05fca374cdd82d21322668c17d030602f42018d730b7232840f94cad80ce404a650c03b194132a60338208991731142dc8033115a009c0228047186630e406f935b0f9a1f2424187fd10ca318430385d10dd231a4398803b0b8e4dcc1bc840308e64a0261bcd3f03e637346ac8d031b32371c2f691da83df00cc0be81830176091c0f98d7301be1f1c3398c3681bf00ec9c440c38fde030c1db8033247a51d401980df1159030e06f80c30fde22b401940c3818636643f781ef19ba4ae20f7c0752571030e3f780330186037c6548c8b005a07bc01980df192b05f40c182470175322e016802f02fa060c6458c951a2e10ac6774ca981be00cc3f788ad19521fbc65692b902fe32d603992149963084462c4cad864a0c6c0bf826701b64ae2654c7ef0066030c2e486291952193c328842b048e07bc019842b0be618a43378cad04c24ae2656c0330856100c02d8d3f1a12452c883937283df01fc0f74ca980661fbc06f817d030602f432680ba994f006c8574ca1a3e2) (q (ReplayFast.packedGroup 6 0x5bc5eb845b07e2103c1b4836b226e2ef240fc557103d542e034806d04c94fa60a793e8aa0b0c7c14f824ca2d3074c19a8d09049a33a415882350d5a1afc0b78221045617dc6539168a9f30e549ca80490495538619a81df29c153d62d085a70cd5529e19a81df29ed526e0558188822b04545a8949b06a62fd41a88a7506962e7c17b8bf10dae5284879549b822a0c5c5f98335294e074c3d282b10d1e526aa53c11516a20d440da8bd717e604545a88351293e2f2c2958317215e53e4a53825d069622341a98bf514ea156c0bd8b9f12d625bc1a183190e364d6c1f887bd0f861f744538461279a2fc435d8be108c62fa4a5b8077028e13140128509015a028aa75c3331929529e08a8b5106a229d41a98bf50686528463687c3114e529ca888268a94f196ca0254a1819a2f5aa4dc1230236526c5f08a2f0f72149c199889b0e59526e07d811b145e523e19990e6a8ff11ac3549454a7471c143b2537b82d2132a08ad37b2a0a25ac4b78b51022a1c8c9d181ff29e94e8e5f98b512a0a04549d18a75173e0d14a3f865b17ae03342ac935b0f821e1c22783f11796527c0da547f97e62d44a828115046209ac03980c7274629d45cf8345066a3e745f48555033e1ef490a94a121f644241258a2f278a0784a4f9306a7471c8c4b5896f02fe4e8c87481f728fe529c517411597ea04543a4d50b14e90456a828b51022a07d4561411597ea2e7c1a38b5104622fcc08a826b0cb6526c5f886d70e922284a50948ea9372d441188bf5173e0d1c08a826b02fe54145f98ac30bf625ac4b78231066a074ca5381f7049a28bc314947f293653aa08acb5117e62f5c3308114aa1703745eb5505a6f625bc5a8823117e6447c132865b018e541453a95130e46542c5eb80710ab254245cf83452a1e1ef43e087b10f0e113c1f88bcb293e28bca868cd129a202943f7549f866a527aa89d0cd17e954165a8823104ca447c4b5896f066a05fc06980d12a261c8ca68948d03c25164126824b008a1744a82551396a2447c11882650cb62fcc5fa8115068e46645cf411597ae155c063896b12de0cd49dc881f11420fc4a508bcb145e4f64092811528b152ce1a4855b29665012a88ca75018e2fd48678bd6aa1f4d6c5eb54eba9d648229d1c17f0e46530c87593a3273601dc645550d8016005419a81e1049a092c32580bcaa1708c419a872301ae449c90a802104960784a6850cd86924332a50c3332941542613a82cc9e4b3c940728e98a6d301ac9b4547f863e09dca3f54fb814a53eaa52c3330a5e52928fbd1f70e55529e0e983350666529c3d282b10d1e03ec871911921cd529e2978333063e342487d8637294d541e448875aaa0b0cd415b82b503be506aa81c6d721e553566668c6901c23272755d4d51d554f9e19990e70f724f9aa80c4710a3153fe2aa83491b5e04d4a59429d853a0caaa7ec0fb02ed53ee3c48cd0a9f30cd40ef812505614b4619992d0a9ef00f412554f5a1d652340c1803f0fde009431b80b7194543361188265223e031c32d90cd18d953ce0f08ce8a9e309ac13285fb29df01b496554ed82de0ac2a75c725280d51fe87d80ad28fd53a61db8606a9cf1c942d850cda19a5012a72d49d0b6207f416754d186a65342a71c4810e595386059824aa63b14f498e42059f32081403b84caa9b709d4a4d90eb0e4a536a0c3c0fb030d537e90686a290eb159c1aa8874830f02940c354dd8aae1d2aa6dc27521d60d2c393925ea9b31aeca6bc123056d493e19a924f056153560708e5ca9a719a48dc54d18cd2199ca0354cfa5663252a66c34f29970ba494554c983b20ac2a63c1d9056d53163238742a98719a499654c186a6159c87b85b128b219a4137487590ea4cb2a5fc6c1250152f622d8ffea9770c641294c278e461c8461354b9a4f2132aa5bc88d099552d60a883a9099552ce866819ca02340440ce54b189fe143c21e54af824609dca4954ad82d2322aa55c169191606d2a54c1c52835529e05294a58e5e528e88c8cd0a94343543d8852f19a21cbc052863726754f4627e93d0a5a343543d883350a5e375c668872f063e4b42a4fc11b27b1527639382350655526e19a81e10d720aca76dc1491db55266034808ca92f180411453d981724f62a4ac1e10d720adaa49c1432775524623286c8a33b02948ce548f835a28baa46c18104ee43a2a43c52f0666521c0c5545981a65162a45c1df023e0adaa44cfd51ed60afc7ff5487a232438aa42c1df243951fe0598024a8f31a3c396544386fa510a8c3c1910172461a103c077040d51d636282b4a8df02ac40a93f4a6bf14e49af54698042035aa33c62904994cce30a9332a5e3164c9784875a65621d403b81aaa8bf0294668545d863e0c441929312a8b70c7c18882b2a8b30344012545584f21a32a16c08b044d508e15982b50096078aa0dc2770049500e2b39402a80f0cd4874910b04f216c2a01c16303554f9629c837d2542125a9efd3f517ad4f662a08194a78b099c9cd826aa627442c989832aa74f011c91d539b80e64b2a9cbc1d304494e3665385b1004203629c5c2790655066609a8198a713493c15c538580920e529bdc2f315854dce215845aa6d301a4645536580da08129afc37d08694d7686f81caa6b703342ac819e85330a64195534b83a6479a99fc65b265b159c1aa875aa63b) (ReplayFast.packedGroup 6 0x182c88f8c2f2b7207bc84d8fd51ed6422c82e94f910ba0eec8174a3d86a208c40fa8d4704f64c6488f4a21822a0d4411895491442458413281f9147a190c3354a3d84620d44132817f0e420cac8f38211041a083c38993a9054203d40bb4a21aa9205fc1a882310e420cac08a80c72b6e447c88e8281001e4874658864d1f0e4734382870704522e0403f80a501d21e5c3cc889d0f6256f451e9557144156f6aad8be0ab6f034408a817f06a208c4390832b2b5e442c0fc95bb23ce1934321864908b648742d884012b0207cc02480450d1656dcadcc7372b7156de0f79099205e3cfc2418b91851e2e42aa4c17f06a21c848858231065607d41778d4704f6447cad99319a9ea5162219c96f08662c4c5a8823122120d4498c94e5aa92458298cc76b16262d44118824b03ae44241a894e508b6193c763862901ce4c6488f54e5846205fc1a881bf03aa5164ad8876b03ae1914adb85b088672c4c5a894e5086556ee06980d106a205fc11881d703aa02f401295b12b6954fe17c822a886725ac4b7876b16a20d445898231022a10cc120916104ca116c88e911b1e1e518c07291e72633083c740424186a205fc90e845b001e07546ea824123cd10ce5a8835102fe2c4c1188621016e02c4219916104ca4474a3181f72a7e479c01292b1041a083c07a80f102ed10ce5a88b13046202dc310876b06a205fca2c80eb2b6256d488f887f064603d407b80f12632108421995b9834e146298ccb5106a22c4c88f80d30ed6479cadb82f90ed656e48ae87150c2a087422e8e811e7e3f5484d905d26323daaadcc56502ee131c04592f4ab6f182c17c871490ff0d440bf92b1065619ac6a985f90346386c6da887f1a2556d611881f904c216c4322936cab631c94ad5c27f065553961188d4701a225bca72824b037e075417795aaa9cb08c46a380d301a20d440fa911f05de05fcad9921d0c4253d488e95b129c956ce0ea803d044156c62d185a90cd55396177802504f65392ad7c5ab00460a02ad6c01d001e02f2ad5c15b282d56a61f78518ab031a249d4953f001e48720a0d1e70e7a451c0eb86892b0104f60a080050279569e3598f86ab4b0cc494a55a3aab6446480955a1837e070411141ef8a7607ba14ac1070529567e0ea80b7049d567601e80bcab3709ec16855998aca49daac8d0d1113a31b4a0280c72b21565e0458176ab2b0edc22e558b8a7e562aa50d4a114e9564e3598710ab23196c137558f8296322aac6c52d27e9562e32386b10e754ca61a7875a8da314fc3a0873f0c82191c99446858da21a144508ddcab1317d42d8556f8d1e55baac3c6b30e2d56163ae8d3eab07002c06c5513869a544aac0c53b0d9555fe2f79254a7830ccc9e0557d84f636fa11ec25b047955ee07e81030efd55c62ea9570aaf307fc132546fa8de225aabbc0472aeb173c0f25573a1a231b2ab8c04103c955be0e38292aadb054c1698bad099555ae2e7824eaad31a3c38855678d6e1a9c9845565838e093aab1c04102ed55862e586ccaabf17dc9cd555d851e438aaadc32f0a52041c0c55117866614bc3d890d5222d5566a75911925294a961a292a4a22f334488b872eaaaf0d1c9dc5351809e4d42148c7b30fc20a429e0c7b121aa439c14590e2858f04d42aa82c727820672897c5cb0d8d0a568978294aaab1adc2d8555384a20934023934caaa30d9c1b08496aa9f1ad429f9422aa9b011c02282b098431b5c3708c20aa973aa472d80e11dc9552613286292a8f07e433553098cce4c22aa2c5fb0cd5508e19c94230e85550e7818ebd01c239d2aa0c2b500960acaa9fc26504d653d4904553d834e43dca2c553b802a002c05f55398ab60d240ce553786721b0429d874298db0d2463655358a7210f4287849eaa67078c02082b0aa630e9c1f5552f8b9e172c15b552d8cb6031c134552b88ca54a61be915eaa4f070c0e08266aa4b158c3ad4cb584d632d4133552381ae511a0f1c2b12a2e078aa90c5d50ca14ac639392b0aa3f119429c837d092d056e0ad8155004901dea8d807704c9045608a8b12aa3b0d149ad538b8e4a4e2a522c045008e0ada521ca4314421b5c522551b84d60994a8cc5fb2595520619c86b5290144c629c9130847b027411e54c98d6a1d747f149a788da1462092c337024a53224d1c9a3134e00929d6d517275a0ac2808c55b0692434480855178562176415a52b984ea4ae2a11c2b30baa508aa63c11f298d545629c8434aa2715940ae81aa897f1b6423184d5026a12fa3bbc7770101544627e8498a2d314442818498822b2b0c1799169022a2b0ca87c1d32841045656182f3022a0cd456181d316a2479c398864d0c861c848b4817d21d61afc35686b512de25ac5f88b9f0b6237fc0fc8bf504461b5c306845f213554362b390f6a7bf17cc3ad51699586074c08a82f3145e45a47c382b7179603ec29680ab29361ed440a950d0c6e4f7aa86d1691586074c1798ce8a99b1b6490fc4631b1315546c451699586074c08a8335243e19348f38115243e193419a8cb1036a543456182f30eda53348b4521f836a04544b5896f15860bcc0e9921f0c8650ec5a881f906a2447c2f98222a43f2b0c17981d3066a543c158811f243d543e6848ac2aa1b28bc56182f303a6045435a8f87056e2f2c07d81230a5a02ac5f0949b0f6a20545178bcb0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc19e83af065609c49969403179614b464a87b50f6620543f093f50c6e479c0e382930d1e1a6c3a1853b17c1500e19e8f870c421a2498453198296496617694169f772c4c0758b511fca1ca408a8b81145e248cad18bcb17c21dbc4b5896f1bfe0d4c99686672ace3eec2d88467236a220c13f9403024251627f2cfe5036945b6a67935aa1cf0cf4352873ea19b007c00c952293c3442c19e89e0a1270cf41954fe59a7e03aa693c1f505da349a7ddc1d70c220be4111822b04c252b27a4c8830a1e290a792c09f14853b4eaae90e6948714e421e8a43087530be1258629184b17543274295865e0a54aad4c218db213543804c1b813e10025c9c01d002e0362521c37d08b928f629c8519083e127a510c637049d248e199955890bb02dc12540eb81d62fd2219c68b08da0a0220dc33d0c9a554c7c340eb81d62b0a1d7c33d014a02ac884864d179503ae07581b484932e045f882db173d090613e82ce842707d41a590cc82ab07d41a5911e828311bc34640eb962603ac19e830f16a20d44118876b185e05040aa81d504860904106821904ca0344069896f004a0bb41098b9e84831dac1a882310482351c1328b9f041e288420d424183ae1dac1a88115075e2e7c120911f223a1b1c0d381a3147a05bc2194241875e2e7c0ea8c2f0ed6083c4b794590427050c0d3843282ab05045a88b1301d60cf41a8824902aa093c1208213223e18a433585f32a8d084e1208b1316a203ac19e8141049205543b581f504262e7c0d381a308670454219424196262d44075833d028209240aa824f06a2090488f916d0445090608a8b51162603ac19e814104920c3c1d78b9f02aa1dac0d381a30482085c219c41b1486308436b9277184a2e4cad18c1a88373a640738ed28483098412043af86a24ffa124c76b06a208c408a91611a8e099488d911d173e1b1c12482131e49092608a80c51842405c7dd90c905122e020aacb1301d605045a8833d0ed60c3c1a880d302aa2e7c124911f22360ebc0d1817502e208942f9841b09964d8c7ea8f6b058a426a20dcc2122ba3eec7f28f4921663df474c9075006e248a1d7c223044217cc045861684932d4458980eb061e0cf43b5814102aa2e7c61781150492084c10a81a302e2106c21980b70092116c0f9908b210240bc79f847f075d10ce4b79458883703e4a49846d0cb2514c6108fbb216642fc74c90c920ea1bdc620424996a2098458980eb061e0cf43b58155173e092418a8115086625bc20d80b7008a116c79f81f31ffe0a1c5c0441ba43a09846178351046233bc0a18c2f02fe069c20d909b1ffe0b0c7b5441b88ba10a420d86130a3211bcada4433886608aa0aac0d1185e0d440fa911f29ea0bb40fa95b302b636fa0a0cb51162603ac19e83510462050417c815504ca0844849415596a22c4c075833d061e05040ea815505f221745cf876b0346424c30a845d2911217619e876b041a084438a4155985e0d4411881f505de351c6df911f29ea0554a2c414196262d44075814106a208c412794e516262d440758141049e0cf43b5835124b2447c314866b0c16217292cc26124b20be412052598c2a085c22e887e848308ac045845d212a19ec8454141985e0cf41878249048605041204c2f86a2168c2d4866b2a4d09063b58351046209041328c2f05f2424e3b58714985f185410b845d0a2f3c3c0728e8084831dac1a88b9f0482447ca7a885d0c2a117428b803d28b2087c0a1948890bb0be4111424184c2217430a824090bb54fc219c08b048311748498679212905060fa82ef1a4d03ae5898b510462050412581d5037e4424219835102fe1db442e80eb0e421934321832b185e0454ad78231049607540df835102fe51645cf845b2b6203d4763931901ce522410c8e8081d72c4c5a88231028244241a894e5022a2c4c5a884330eda08c40a0824b03aa06fc42e896f03ae0d440bf945901d656c4363824101ea03dc07892592633075c0df820f2b6a2e4622d887f9d8e039c740424186a208c4a7381f910fe447a0a0c17f16a20d44589823104821c84195910b086604543b68cb10282190c3248c3d263230bc0bf83510e420cac90e845b2b02012402281f31e7e40bc39f9099090614ec5c8531986a207d442e911f007a19ac2f982249e4b3c94510c0c518410906219876916a20d44589823112d6288498c91e729ca479c08a896f02fe0d443b4896b0462090431080b70c8a5164ad895b50b62447c2f982232a8f05d41125319822a2c4c5a884330ed20d444b58a2112de08c40eb931922c209940fc820f29ce447414080f5035615945cf8c211e49539e1a8817f2562539c1955319962607540eb811516a210cc3b4817f06a225ac510896f046256eca2c911f01d656c443f86c701ee03d4078925996a20d44589911f01a61da45cf81a7147a086492c84c925ad28f651e821d02ed49660d384cf18423d247be8fe520ea3a64859802b124528f6114808b08ba3ffc7ea8f6b2116426492c8f3e94430d440fa911f223621740ea80b724ca479a42ec35103ea447ca7a82311a8e034c0688a3d004a03ac43f443396a20d440bf8b13046210cc390832b22162884884824b0c86075451e885d185f4584aa3826490bb04540bf835104621c8419595af0c92190c326910b01a25164200845b2b6203dc07a85b103f2) (q (ReplayFast.packedGroup 6 0x1b9ab31c5e50c0d534639194d0acc3153c2909580acbf153c647565d86961d6a9f8c3390a6a4fc2b2bc02f0b7e0de20e8c5c703a1527619a90e9293a19bab2ad6552cae39ca8ecd2791cad3bde0728ef690bf100c22c47e58512163e15f82e10fca163c339885e8b1f1f9c3f288790ce6163a8e2d1d92389596e3ea918f05c5596674380e71d993aee0738ebaac9f593c82e5657a0420f1c8325655acaa3a1c1de903aacab0ee41e08e68ac9f42041cb964ea41f17c490756539fe60ee47f656519fde0ee47f3564fa05e0ee482e53578512072a2c7c6a30b1e4d5aadfc1f320fa3d9cadf8fceac9b3e9c80190a700764dc2906d20d039d592e1449036ac930a248155647851e3cbab22cf73057e3f72b21c531092d59067e683b91f8d58fe22e9080ac7b03ec24e563b8a9e15cc8dd8ddcac73143c2808496ac6f141c2c34c7dac2231f26acc54d1ab150c629c849683a307441bd509983e642641448ffea53750c40c44f8f9f2e0ee47c74f4d9f5a3d3494d544d8a62435a9c4c33503a64e22876d44d0c9e1c9c87652b3a91e4acc0ce563584ea0ba49b756338d6a58123aac3530ea958c62fa83aca6db19049b6562f8c8e1af43a1562d86924ed2400c56b100158ae2a484d90ae14fae809869f27d5531e197818a897f155425f549b8a5a526aa5fc123297d505629e941498c3016c63051db805a476a39ec33d0e7906661a28198a8a70bb4a29549385e6531a971c1132925245e11c92e2864b00dc48b414184fe0502189c325007e18dc1898250aa4f00b40f94e158a863852677d52719dd4c9e3769326a67b04b499e47ad80ce1eb2647c521191d58a61a38b38ab630604ad854f38b9653ca9dec54d277a15c2b13cac9155e53fc5265625856649cc158562382a6132ab10c30d05a1587e5338daf14f55876b0d898f09a2262aa6cc2f729b1586e26b84dd1389586658c943915f94cd60889334abeb1734afa4a878a9a153c2a48a86ac2f2ce45ab94ff169d5856ae7861cac2703940718e20ac23005400580baab87570c2b9560f8bfa16c2b06cbe509a22fb2b05c54f285d582642685728d87126c24c86c32be301241c84e9fac1238bc0738e9ea70b10c49c255af847618d2741d5af1e05398e8188e632be23a0ab04c0e301ca388ab03c50f0a02126ab02c3390e8535666ac8572a77b4ef44255603862e0c341595601803a003c05f55ff84f246d2af9c1bf2be5521619a824d290a0942afec5430e854c7619b931c822f11a408b55d584f25752afdc3c920454ae60bf92b8abf3091ca1055f786ce1312afac049261957be19a81df2916307c1585031abde40c41de905eabe7070c12655f1877639b2af7c3c30792406aaf6c51f0a3a2f1aaf5d38f08712916522922aa66b11b499a47a98f5204eaaf4c3390e4205f42a1832b05361d0aaf3c5cb0b9e0acaaf2c5cd2619578e290851d17c9488636b86e117d50b2691082c8abc328d40558bd0aa0b44f43964f718db23dc2611c5230a3e147451b4c1f866a541260ccc1f09b2137c60c4c1f9846134460f55df867250ec3a14d818a9a3602aeec53f0869540613b832304f25402ae7c1bf2b9d27ce05589f28f17153c3c5819a80a3076402855db9776138c5f555d984ea0d3c166411784ee045a99ac2772669509e2a794270335575e5a48c951421575635791b481ab003400580d4aba711ac2644a3f8a42148c28e8a3eaba32e8c9528becab9f070411055cda0a241dc1e18e74ab97174c1c653858ba64e12ae4c317061a0ae2120c34f0481571e0b9816d261d571603780410119570e8b2819cab83153ca13819cab7f0afc27442a38082526214cc2a305314b96391827525c956f60d18176ab77175c36255b9866a07842e5824d19d20c7c0b882b8aaab55545f584df17bd56de0a684c6ab6b01c40399508ab67148428f8bcea837442ca0d832aab5f039473a55838b3e164c362547b83a651eaac0c57322ca067aabed57d17c613745df557d89c6137c5dc4c0d8a42147c28e8c0caaab13642688be2a8eb545ca3a553f904213baa50c549097551a6aad92b325494c6600b800b025544d63539554a22716ac2cc86ca953714ec8e7873e94430ccc3d890d519a22a6c0528a20852b1a6c14a4fe5a2261cba075c0eb158506860a781ff05a503ae08a931916a20d4c0758b132a7e29d489a8b810eae1d542a385630cb62e7c5eb94a117d20d1409a81a10f7a1f0486a878726fa2f2c1d78fe517e544d698c8723069e03ac0be8b1306762d44118832b04fa351c0aa81f52a7e4334176913505a6075c0a79469261144d689a92150495557608e8194aab317248915139a27232fa903cc39240e10faaa4c5d90d8d441e29e9106998b00bc6625331a6620202776cf191dda1bec7914f1b9e323c6c37e8eecaa8f1764366553f835a03aa755ceab1dd945fe038917f02c1548e0069582a9cf0794a72c00d0016035a39ec6490d621cf2163c345058d533e29d8496a95b0a1c0f95453828a55f2a01c6bb26dd4f6619d93d8824f14f419d80b3024d4c7e0dc931f03d94ffe23584c4a63303ac0d6874917e93f9619d8331252a404c5e58be1023a4f627ddc2170e2932c686a929493c30d2c9ff43af867a32c2075cac3036a3f945a88b1301d63eec98c811522a20924391835302fe27841188b81145e25bc5f98bd717e2) (ReplayFast.packedGroup 6 0x16e43928721054e1764366954908e61ba41bc91292cc5195e2ed87270e420a9c0e98e05192e10c432b4885854e5522403cc390bd7086410d81eb18ae35142f58885167617e46d18dfb100e1f5c4a64807900e24a24a6c0592afe37ea494d1c11bb1221610c821b1b062eac4a681eb18ae0bcc0178d4500b21c9439095491bf25a7c04045eba4722eac10c821b03d6315c6a280591bee4e043eb82d50bd622146c145eb9a8a01646fb93810fae039c64688070bd6176c9468dd91b461fac4948d06a5b70a9470c52398432086c6de4bab8432086c0f58c571756360c654c3c71bb119d63938327063a1c8c2fc92f504ca19d25d5c21904362eac6d183a505e638625d5c21b03d6315c5a2c3c11bb1253617c821892533514193831d04ce37dc6548cc100e2039c96d8c8c874b2cec2fc8df7074a323412386791be50e961938315014a09446488dbc843307ac11483a50432142c18e83230a2206fc2e795891252182c30685f3059e2534262872316862d1491c8bab174e1b5470d52398e462f0c9108e1a968b1c8c5d48c0517fe1b8470d4b438e4227b6391876693b72e545bb82db177d2536191831d059e06fc2e795890a1614444a68db1098a5a5a4a6c3c11bde251e39087230eca25162c28db8925306fc2e79589074a08640f587270e4a2cec2d889291ade00bc9bf8d3d1b624b0c3eb894185aa4bda494c50b063a1c8c191851116860ef41678929128a18544cc89410dc213144c7494586460c741678723128e1c8c4a2894d13da1bd46a1494d8a16144437086d7098a276a4a2c323063a0b3c28587230a2213144a24947858225344a386d5168924a6193831d0e463544b588267125238425a2d239241d2d0e6c78d3925861f5c40391c11afd0e96a4b821903d606fc62b85cf2b12312c1d28b3b2d4a311a1d2cc3f0be2019c193831d0e460c8c30585f3059e319c1338c5f24220b043eb8b43168a201c251866107495a96ac487270e4a16c46258c3f0e4e1c8cb5696af2d495ab61b4937eab131c9c39283632b1132b62da889e98e300a40158c70843307ac6568d55167608646ab85f5045108666568d55167607ac6218397292e357c2f98d6904321f5c40391c11ab932b60f5822903d6310cb568d57077a34dc193831d0e4606fc2e796b30c1a17cc1338d65195a2d7e3308b5ead6734dc39383270e4a0c7439185b12d62099c6b28929925232b2b58c72329e95abe193831d0e46196c65682671253198449456ad8e4e1c940df8363292e357c2e79588a92f07aca4b56ab90d20b54b5056a98e4e1c8c57656a79b3e35fc6f185f916755a963358c5ead471ba48ee8c52ad430f24442569f8f1e37648a29006ad3b0f0c1e48d6ead371ba444f56999bb20f0c6295697864e0c7413387231a7a0b045a1cb43167e5a5636a8b44ad2712e459f56899b2e0ef46354945929a251436a8946ad031b846b48d51057e343a9bfd37f18a6367c1de8d7ea6ff4dfc62383c11add4dfe1dc83c718954936b498db8993319ec6f146e79aba0efc6ab42199a6e35949bf938083d705a437381eb0432083c10e8c990a161444267968106460c7416683b72d0a5a246cf938f1aae34f46808db12d1e0afc258924d176a338c24a8712993305a40f583b70a16144464c5693878a35dab48cd6b0de6386ab47c6f10dfa35a2b46c67b1b895a2e6cd83bb1aed5a261df9678ad0b5a141dd83bf1afd5a166cf83c51add2d0633d8e128dcf05a410e820f1a8a08646af8d070dce368c2f8816f1bb24a5c67646e7843a083c0f5821902d235146af8d07076e1b9c97a8df70bd605bc6ec8ced249a12c46fd46e79a8a357c68382bf06460c74166832704ca36f46ec850b0a2237f42c28b410992135c59f41eb843a083c10c96850dce19cc6af8d4503d605a468341eb80c60afc0f556858dce19cc10c81692d0a1794b448cfd1a1e0b040f6568980c64952b42c169041e33ec10c8d3706460c74166850b0a2235446a184c909620b0c0458ba6a6ff355c0338d36a63f35040338d9a99871bcc3788d5c8dcf218c10c820f043a330c6af8d450dce368c98f91f51bb14c7e10e820f0432218c6618dfa96771c9c39281bf06c2176c2d846e7843a37ec10e820f04320d8c6af87270e4a0c7419181bf059e2cec2d885d91bf21bbc3418d45058217bc03781ed0faa210c9bf86e69ac7188c98f4b3b9a8a0b04193831d0bf2099c0458b3a998701043938725037e358c1b1967d0bb616c42fc867d0cf638046618dc4acfb1c9c391967d0cf62bb46b2567d86c61c9c39281bf2cfa16c42ee85f92d0a5a1e33d8d8aad0b16e433d86070de63842b41c67b1c0159f62ea85d92cfa179433e8d48acfb19f49538e049ac7358cb41967d2d0a35bc9d88d9ead0b5a146c791f51afd5a1603385b9276222246f456838e421c8c6ab8d552cd21ba46ad8d6b0b0a1d92b40c5e30bca34f2b3fc7230ce159f669e8d391aa21bccb344d639ac619f46a4890b1a81358eb3c8d630cfa59f48fa8da71216366ab3ec0ef121637426b1cd6928ae16d46b156798cfa59e2b3dc67b1b55358e6b1890b1ab559e66ef890b1b7159de6d18d83077a315ab3ac5b90b6e3632b39d38f08a64e52b38c5f100be437c06f566f80da0104107808cacdb175ca26566b8c7e323ab34c5b907764902b33c47d0b861a8ab32c4ad0bda))) (q (ReplayFast.packedGroup 6 0x18401487250e424e7c61a916918a61b143748c67095a3c720f5c7270e42193a030c2dd03d60edc030938f26fd17ae01485150a0610dc62c843480c317ac03080290096048caba45eb80c20edc014861f05ba07ac01485eb26a24dfa2f5c5030a223682030c06105ba07ac2f2cc571b460f04b4c406185ba07ac2f283c300c1179662583bf18a50e96b4e8c4b0776311a16ec1eb0052010416e957526a20e94b428da2874b00a416e9351008255d40f583a52d0a360a1d2c3bb0b690b7618e83a500d2142c03581ab00da07ac193832305ba32dc69e8d0104ca0b5c6d882c5167a033452c42dd874a0a0c035806d0bca0efc2f58d431a0a0ddc15f87d5231e0b722f5c1eb076e140c28896850dce4e3c8e38c6e8bcb0e9418e80690a1601ac03681eb00520c9c28882650bca17ac2f98447899e05d409fc31d06460b5c28581ab027e342c6528447154104fe09f8cab195e17fc665413f827e34dc6a884b905862cfa09fc13f1aca38442ffc4b9267917ae18e832704ca05d46838d45063a0c8c5048d5e8bcb0e9400d87270e4a06fc59d85b10b9e360c2dac3b91bb10e960148041054b0edc04642099aee36e41dc8d9a83d70edc0f582a5005257120f5c1eb03ba08246c181dd00520e94800420983d60edc1e585b504122cea2dac5b51a7201ec93396868b6b07a461c443f85822ad2152c1eb188e0edc62780292002176c1938315192207b6436825083d707ac0f683c5037e1c9439383630b6208262fc8c9883db07ac1e283c9076e4d040378c5283d700a40ee8ca918ae0edcae241dd837e173cac440618796367a014c1ed042200a40308da3041259ea030c06103da08441918511037e0d8c2fe807b00e617540eb81dd054a07ac07380e5191a330491d8097031e4c3a152c2a503d71c9c39181ea854b039c0728c8d25f2330210cc67d1b8107ae33e867b0cd63802039c7270e4a0d8cb074061805207b410881eb0e4e1c940df8c5718960d8c2fe85b10baa19f462d402983d600a40f6821118ae1c9c391867b2a8a317a014c1ed042201cc5a281ed042201cc1068d5f00b608646fd806110121e540408029191a376441b8473272a091e2128dbc80c301cc0f6821104322cec6fd87270e4a0d842ed92091bee07f40fc85dd1992018442a84a319824c5c683421980b601cc0f682111b0600bc040878d23da24a46fd42098e4e1c8caa2407383da1c9c39285e3078601cc1b085db2412082410c80c30dfa1bcc6f440c38e4e1c84947867b1b8a030c700421980e60f0c02d886323da21a416a821923824b9c0738cf71ba2326c072842524da332a10cc05b010200ac10c816319d5086668288551bd108260f680730e4e1c942ed83612412083433d8d6480e701cc104821918c216e4017889f0dd2251c70b42198b7200bc02d87250e421764b50889f0f1e1ba48a286c508e62d02104c0731b1a17640f687250e4619f46c3867b1b1653d4a3140738786178c0f6820d04123554953886323da039c63f80e5196601cc90a81a319fe21546c7420983da08341e1805b18c25aac2f192a71ab907b60f582190bd607b461f82091a72350c6a883c90b7200bc39287210bc21bc4a2b858b10ca33648a282a5168249fc23995471a9908260f685eb1676091c69e85f90411091e0f68d4103da17ac0f58c3f1a86091c014802b18f233642128c371a9a0ed443191ed23823542123c1ed043217ac0f58c3f009e086c39285030e42144407380e518f232ac212922b24da4e549cb824709363524aa485b52d35082633d8d4a83db086417c81eb0bd617941048219087e218c33981ed0bfe47b4432880718c616dc62988611896195c1db83c5188e313c64292388caf318c633868306c6314c8a281b90e4e1c9428187210a2206fc32b8b3b0b62311c24b85d506b211f462d885b183a18ee31d83728caf319c193831d0bf2099c32b83a716b9218603383bf253e319a32bc327063a1c8c1338b6f0dc22daa2ffc1eb043208242f586e9100e17fc631443f83d608242f5843f188e176c32b48078e4a1c8444246578e4e1c8433e8c4f0186316a21fc1eb041217ac2f285b9087e318c2ff96690c0e312c1db867b0cea317a2ffc6eb18cd10fe10485eb0bca08640f587250e420a9cb519548841317ac10c88070fa6451421f8bab0bd6201c339886304120f0c33e80e70e4e1c8432b8925192e17fc70246578bd619f407387270e4203bc64d85ff848e548221fc2190bd6201c3eb82d50ce6218c10483c3087e039c33e85ff076a325c32b92be8bff145428585030a2244a42ff8ddf187a321a2ffcb3b072e17ac10c821b03a6195c37585ff01de21846e852bf987a3812894c5eb248216dc6f2443f8bb61c9439082a70d9a552424a8707087e37ba104c8070ce6218c3eb82d50fa645142f58219041244a495f443f887e33e2894d1291675082610492bf975659d402c92bf2d424b6e6c686f71afd4afeb3183cb079219ecb534bab8e4a1c8415385d90d9a552423987071b2e2d062dc83c9257d0826392872104122d045d542098e4a1c841048b41854e55243838b408413179496d8c91190a36b46cf83b704114b6e91c83d1251b19f46d352398bb60c9c18a85030a224e3c436849b04a24b6a894cd9b0bf25a3261cc6752d0d2d065a096a91b692eae2da85b71c0a37246488dac929b) (q (ReplayFast.packedGroup 6 0x34f22f5c1dd09525aa46fb83730cf200d2254c3730cfa00d216ec0290e4a1c84473426f82de338a01ac00704de35bc6d382dd1b4659ec01484a918963164641803505ba368c2dc80610e421c8c170840319aa451443280e3196e3d3c69e82a32cc6114c37487651b6912a60148c5901ce320a16ec02918b2320c2ea82dd01ce312a16ec06100520c9c18e83e31866494416e426f805207741378df318b2323407384a918ad09be393872315da09ba2c4d2790ce912a61ec95c484df5a1c0308029037e09bcb41867b18b217546498073006a352cb3e8e11129a2494706426f90ca451403080290cf6380462c8c93006a378c3fa927f04dd0dce39387210bd60dcc0038d9b03ba0ed20b9c727064e0c74391866b0ce217ec1324007800e35dc31d85cf0bfe05cc07d80070bd6018401481bf095245a439287210d8a1b343748709050636e46e88d5b08fe227a254c0fb0e4e1c9428187210a22127c6e484a90906162431f8ade8c77001c6de867d0bff001c2f587270e420dce6128dc082e700a4281851102e64e7c24b83728b132b644788ad50b621a5c3048ad689532b2c23e8db8876b19f46de437382e6001c2f582e11b8200a49cf8dc90e4236e423e8adf0c7e2b52170c7270e4230920b9c00719cd04fe33e8cf0800f018401487250e420b842c485e3000e17649cf880722d21ba436682a7027e16e48ee858b10c6336c8f68cf70bc60e5c39387250a161c8c28884ad0bfe131447b8ae523de3364904866119e504fe00385d90e4a1c841708029273e45a436682a70b12178c0308cdf1aaa04fc67f8065095e1fac402924525fe0b0c6c7413f800e0b84014939f00c2337c0b48c4700b64b9c3c691ed06e5001e2c485e305c204fc1cb80612cea001c96d8d8d0c0e218c8f687eb19fe05cc2408cdf02ca311c1b9d1c11b1d05ce6c685110a06125c0308029062a0c8c56583e902ca337c0b688fb1aa9001e17085110a06125c2c485e3027e0e5c030802918c2001c1b98acb07d205cc25483b50dee218c2c591ed0fd605b466944a98bc633d43fa87f723da1fac0b68d0c86e711f423f8c6302e633d2003c58905c231842f18061000e11f423f8d6718c633d437e816523ba343443191ed0fd5001e2c4967505c2144428184970bc604fc1cb806100520c543908323159623cc56f83e90082001c0b282b503ca2aa42ea83731ace3e0c67a43738bc60d6c1da86f70d2a2194431858b10b2451431d8cf0800f1c8c570872115be178c1cb87190a1614442638adb095a12bc25484a519fa343461486fd254e001c43291b7228a0dcc29583f10fba2284888458985c204fc1cb80610052142c28185111b06162424b8df908fa2b2c1f4871f125205942638d07095e2b6a494cd5f1bf20c541918ced11f70ad41458aa88b1304fc6c182e1072e0184014939f100e45a4676847f159616241f448078bb2201a473c5d9273e0a9c8b486cc8b131ba46c18ced08fe05a468384af2692162478e489f895a331c41b47fb82de33b238fc47d0b860e5c030850b0e4214440b98ced0e3e1fec3d1917d02da131c68384af25d64c4434c8c1691132b44565869f154d22166af83970a160c7419185111a0e133c16884b905862aca170c2e110c31c8439185850ed5216e16791ea8bff019c44442e185c204fc6fe8e131b2e17fc33e8e0a8caf05b463545ff8b72018401487270e4231642ea864f193e100c01a91f10fee19cc0718ccf1e9e12868ac8d52888f012c9bc42e1827e19ec6ec413f888e04fc2e7839700c200a439387250a160c742818723064614440df82e1098a128440384970bfe35fc6f2865719d64eac6ae86ef15d22b8c47d86e10b622ad42fb82ce8caf17b402d8723090640143fb91ed07462b8436a8adc8bff111c170813f0942142c1cb8511098a018401484ad2382200c402914522fa195c2ff86ed200e4c146aa93ab19bd17fe014813f05c2142c1cb84470a22131425085cf100e12b432b91c1100645140308d8d1ace17fc9d5847f19e9195e37a8ae28bff00bcb2b83750cae100c0f544a18b9e00a43938725037e182447585b085c3111c09f85cf00c200a43938725037e17fc30485b1194e004caba8d8f005e0a0c374805b10b64b2c15e82eb1ad20b84250808090b70c9c18e96b104ce239a2ffc13f005217fc0778c5901ce326a2ffc6370b9e04fc01486190be619e42ff46578a22140c24b850b072e13147028d871bbe195c077480780521c94390939f22d21b122ffc0610052362c6f18e011c2200bc2df91c11006451493f871f04df38349cf8cf2827f00a413780412aea0f8c151808d00d604fa137c5cf04de07ac0148c590e4e1c8c6238c2d088e114ca328c53006a173c03080290e4e0c9c392831d037e317c2f480e3186217fc30c938d278a0af4635870518ce318c25693268bff1c8439186090eca31aa223c5cf00c200a4193831d24a2440c16ec267153d09be13782dd18b509be2e7839700520c9c285831d0a2201041f1925105460234035966f04de111a09fc50b072e00a42e79251064e0c74288861f220609bc17b84cf027d0b761cb850b0a06144462385bf05ba318c2ff849718a61314633865788fa1bb42568c148bff319c6318c470b9e0e5c03087270e4a142c2818511037e125c62984c508fa12b45fe89c50c1216c216ecc470b9e) (ReplayFast.packedGroup 6 0x19c15b9389088e3f02221c36306c2406c2d385a10042110422190351de619bc95782611eb240e47e085ed0f5923de2398409100e14bc0c2872906c2151447b88d30ae621343d890d5291e438c2408d7f1af643da204c52f02f21c6c1b2836109fa151c47b8573109621343d890d5291e33448718c2b014a18dc21e892908f2120440684091336169c2d0836306c240ec80d8441206a1d3c335492986ca0d842a3852f09fa23dc2b9884d21aa30ac31b87b119a2029421e88f30fe71fcc4cf48f7900e0d841b389372b462724494955091a70d8c1b388d28853201c199852f06ca0d845658429131633443da87b10f722054426889b0ae630ac27b854b0c6e103c47b9515137a49844da498b814a10a44038acb0f1a1ca42cc83650b560d844c589a915aa266c8e986c514b226d256ac807159610a4052898b13520d84199852f0a9615cc42690d5185649844e6c637087226e6479899e935314bc1b089a9137a10e42a586370ae644f4615498b900e1fcc56548d38a9e15242a588d32b6e26e247bc5730a8e23dc4d447f3866614bcb3592950c7e13dc3f944298852201c394876e91ef0d8c1b385732636153c4d095b7119d10a64038acb066614bc1b283611b26365c21490f70a8e15cc42687b121aa23dc6688c2b014a18dc21e898b24c232544cf4429900e2b2c29787290b3216ac1b0903b0852262c29c86c5139a26f482684810aea4504a47498b830a004c1b08021017a26a40558eb488530d844038acb0a5e06143948013004210a44798539109a02f42b98eb50a9602ac4cd442986c240ec26f84fd0b3216ac01086c50a8a262c8268429289e1bec0b4816b255e3aaa403cad50b0a16044034ad586c240bc6bb8d7313212b2e4ef852f0e5216642d58361126e0454ad188450d8e272444c849d0f1203eca474aa1902a103252cc697205523be22988ee938b022c30c48ef8a6623ba49bc115126d26462be858321ed263e1b195f69317271426c89cc91e71ec486a92f3291d1fde2b295b68f1b1fdc4c8852f06c61e34277857311e6151c2a78549131623344c7814d27251e363fb8361109a1ec486a878d291e438c07d868f093a262c4a3845d204528264948496929b446461549478f624354a47848321c524261b083670a622424494c92509311fde1b083671246261c29988ef0b0a1fdc4c5849722be249634780fb290d1fde29988ef100e20dc6f58def0fed24261b083672c8523ee391855f21ed23de1b083670f624354a4790e301f61a3c24f48f388e614843c6961d109a15cc2a3854f289e053446648ef86ca0d84a1f84370c6e239e05294a4906f11f423f9486900f0d846c98d970fef15ec87b478da1aa1ec41b090e3291e1a3c07d8481093a262a38fc36306c20f0480c471989060dea31dc5c1266116de01c85c722720dea274c5930b3a194a248c5c500764834b33445580ae00b40404447838216c4653801326a50dce232951127250b869c28c3703290b7624c93bf093507b62e091e883bb1be427440c3884617441c68491091a1cc4876857908a9018601d83788053013c0038c772749001e39287270052018400383610bb64d4414181ed1b720b741708d5b018611cc0ee8dbd06e64824b4643739a820dcc2668c4f110237420eec1ed000e0b846ad8db9167601840ee85f706e7366c6e891f51a81030e0f682e11ab636e40038b3b00c2030c6de81dd0bee0dca061c1ed05c2356c6dc8007167601840618dc50bf217ec1b9cd9b263e20dc6e840c383da0b846ad802905ba001c59d85dd26a20a0c2ed80610cb6030c9ac886685c30b740f68db90052001c9a882831676176c03082a7088e3724673848105c236f42db968d0bf217ec6cd931f06e63742170c1ed1b7200a40039351054e37242ed844719ce1204281851109364e3c16e8b3b0e4617cc3048c131b890b760f68db9000e00a49a882dd1ab60a9c6e486ed1ba10b7637a8dd083db00a400385db20020c9c18a81ed000e18ec170871900524d4415383dd0f1a001c1ee82e10dd20b7438c87210e461d9438f42e18fee001c21182e08fef00a400393510c76400419383150fee4e542128250900b21342ba47f78d762b120f6cc8503d90b76014800726a218ec80096730d760b7417087f70e422b9c56b863f0b0a382a3fbc029000e40049a8863b054e1c6416e8f9107ba1e342c2871e8f1b5a3c6af471f8dfa37f238cc7190b0a37ba38cc63b0052001c9a8871f0d761c8439187188e3f00a400393510c760a9c9cf8725062a1c84191938f272a51d41ef83dd07a2109421186e918a637646cf8ddf18e232b238cc7651bdd18ee0148007200218ec2ed84470a06144424d939505bb109421182dc8c77001c0149001064e0c5431d9395084a2422351c6611c2519d63f58cfc8c7700a40039351062a0c8c9b745ff99865a3c6f445eb87aa498a254cda7095a03ba1b9c683253e485c35142dd864e0c541284035a73e125a003c4a906e600d40038061005217ac6b78da306b216fc2e785ff27560b746718dad200a1fdc31d8c731b6918ee2ee85f30bee36ac6d88d3d0c461a0c0dc88588bff001c014831d0646355c6cf85ff0c7617dc3048db11a7a0b3c37a843e8c77001c01a87270e4619e43358daa8bff173c03080290e4e1c940df85ff11de16c22ffcd57063a0c8c2fb8db110b6)))) (q (q (ReplayFast.packedGroup 6 0xafc27191928f5b0d8c1b083b9077e410c0b4816f042e3d7c79992832c81109e1b183612ca50dce0f584d709b6128c38f836106ce082449489df02de234c24c89e50a7a102445e435786c60d844e4837313ad0a961b1836120320efc81241eb929a0d840f58947076e16842cc861706c21c7c152894d03d6251c10b83571f82087c7fa821d03e623dc81d4357929a07ac38f82a506c2251c10b8fcf043e3fd410e81f301be1f1c339837702d23d9a0f5c1eb054a1c7c213821d1f5e25341ab806703d61c7c1528427042e0edc1b0903b1bde37ac06f96710f8e3c643399381131642b21abc1eb0e3e0a9421382171fb907ae21385990b420edc30b9377054a1c7c10f8217043a07ac4a6836110b217c403387ad24aa1f4c3e483571f123fa481b85c126ad0d5e152871f084e085c10f85990b420edc30b894d03d608749bb88590be221ec03392550fa61f241b087ad06ae16fc06f8d251a463b747c28fab1f5a1a0c160898b1ac63ea23d6d0331f4e03bc80190a700761eb4908487b929a0a940f5871f084e087410b821f0b420edc9bb85990c2e21642f8836100be1f4c3e4887b2c9a40ca43dc94d054a07ac38f8427043a085c10f85a1076e4ddc2cc861710b217c402f87d30f920d8443d85c1039659c4b258fe890f7253415281eb0e3e109c10e8217043e16841db93770b32185c42c85f100be1f5442186e91f0a3eac7d682c102d23d3242cc6e906ae0d847e08fbd1f023f5c7ec8fdb036e171c01d91e905121a0c2f687c70f96216443d86390d41109e1b081eb129a109c1dd867d2065109e0f5909d084e19e484f442786c20d8c54a83b70b4e1684335845908ba14cc47d41eb876e18dc01f8427085607aa4cfc01b00424b62213c365133e109c1b38637007e268428c83b7234926862d385990e420c541938007049619424cfc637007e0edc0f5c59903d6267a4a6c363129a41424cfc8ef08bd262e2d785a70b421664011801b002616ac010845d08b2036406b866b0a66096ca60494d876e0d8c4a6457f8afe11724a6cd9f1b3a23bc22e42a58026006c152871e928f408c1dd9076917f54fc44c471f876e22fc38f4945a0620f041e583c7203924de2b1851892670ee41df8e6491a71acc499471f8e3e234a0e8c03b03a124ce1b08367299d24a6b0d89d709a6272245fc8bf08b923c62b1898e917f0d841b1937f117e1c7c47883b907823114477490f878a39ba478c8bf0e3e0d841b1937f11e2312447748f1917e1c7c1b0836326fe495c47748bf86c20d8c9bf88bf11a623be1b2836711dd234e73a836306c2408c1de9050917f0d8c1b0925718a122f61b0836709ae134c45f92b5117922a631f80ee900f153c1a295c28a0b14cca1f440988120824282457f86ca0d9c2bc857f0a310826403836306c208244788b1b0b0a234c1dc8db28413201c1b183610412161445483b91b6923c61b1836506c20d9c4c8964f11df16042bd85188f5b437c9b845058812141447787ad11e2242638f836306c240641e29053043e08747f781f306c60d8480c83c520a6593c1db85a10b32185c9bb86e920b2416c1448683092123c6204871f06c60d84b2783b70b4216641dc83bf204a087c10e82171fce07cc7df806711e240a48f293770dd240ac816868311f3484416087d510865992478d3810fa61f2433c8c2b11321e240e4948e8e3f1c7c1b1836111e11eb647c850511de1eb4204836320a20ef473a83bb20ee08740f9803b043e3fd410b83612c9e2b2c374870502d256fa3d6c36109de21343d890d5128e1eb46688c2b014a273247cc3610a0a408a47bc3610dd21c1481b903905120b048e248ef88120edc00d8013011a23ba47ac61b20a523be282840906c60d844778e7511e339841dc8e6a91df141420488f911de2134277871f878e1c7a477c3610f6243544778cd11856029431b843911e123be20483610f5a1c7c8114837929a523a3f9c275066a4f5a3c6c84d09dd160e0dd81bd06151416aca84098852102404989c92b4624da223c4771019024e3c688ef0812024c2238583106e14122c1c5810b064202223c013030a00843c688ef017a024c3f98947106e1ef422380ab1152234c87b88fb0ac226c44cd88cf11e7033463648d39b6e16146f548a9928a37ba3f9c78d11de1024282c923133d111e1b28367190e3af42bc8ecc8813242422384290a721022223c36106ce2822214c52f088e1414214809306c221343d890d5128e523c66890e3185603ec052868f0c6e54d44b245058126141442687ad8f624354668840b1855141629784478ae6151c46944298a5e111c2b985470851111e0498361109a251c4dc442986c60d9c2b98549098a2682204c0230036004c01089231345024e40383330a5e008c00d801306c200842048429012623cc42684471376268c1f88c95015642da049c4290126201c3f989c88853024c20488070f1a14bc1b3842921c622643c48821291e03eca9489c9088f234c2b944298f1a024c214868f088e110c47a44478a725542221c36306c2185404583e88127102421488070a5e05e438d836506c2568c47b8403126e234c2b9884b109a1ec486a948f19a2438c61580fb006211e424080ff014a18dc406843d0126189428185050d1e1ba42d385a10b320d8c1ab85ab06c2406c22188a907f224cc3bf82f7121e) (q (ReplayFast.packedGroup 6 0x24c4b78013035a259428e81eb109a4354425882f21a225d426f87231196153c0bd817d0036008427e856312d2257c06b8463097e4d6c066893d12420bf4184942724c24c94096897d067e008c08d90eb04ea0ba40ca8dbf2759008e4b2897500460d8c49791130d363bfc2208f1e83530d24049896f09be215c4af4013804608243908093036a05fc483801321ee069c0d49161124125363b68846928f1db41d749298abe1d4a164c2730591243626f9438921315342b948fba11a19ec84148f9800e349468c847d1a6123de443872e90f70c9c43d48f5868e46f2478cfe5280923be47788f1217e1bbc80748f18dd61be480b48efa02a432437990bc91d7152c2b748e1817610f246ec54f0add21ee003824c8b4f0ce49f745a185fa4a521d2c3a52ced008e2d385a10cd6008c049801310f606d20f5c4ef0ae6137c2a788dc8047169c2d0866b0126008c204874f0a0a1dba011c09312de102439181eb06c60d841b3845d08b622dc2b18567133e5054aaa8f1920ca40ec85988e1214a51840ba816902de022c8048f731e86008c8ab48e183d60f8c0728e8683d7102447081eb12a523861b1836107ce16842cc836306c227141f248d385de505a0b0c0cd1e05008e2d0802300360af496581612c89233e22d90808cdb0bc433648cd8ade230e40a885091830e6422448bd867a451a43dc17f10f522ee1aa91d091731e1c428856e916f05f42a090f6916b001c9a948ab869a4a2a43dc7232a19216634d90f4905b556c41684888f5b04749ec4733867e065238fc53f29011a8e35a8339056919b613a834f05a116be3b680ea8aff09cc16d86d9058d14de29d84988a0b1c840be854321ed110e17a81d3056d10a69be914f0f5d10260f58953088623aa1b9c84d21aa404a1b2c76b0e21064e35d929280270d944ba819312fa150c00988b486cb0d94049896f032625f429f89570a8622d429d89650a3610244b4854908c615b442684290eba26141b994448853146c049896f06ca064c4be853f12ae15242b6884b0a7625942318543116a05e46f6880d06e70fc44af4365812625bc0c9897d0a76259427e84d1131e25a20c9c09312de0d841b38373032610244b484d106c9102627e898e86cb2594a0a83648327024c4b787290e36146c2d3859906c2255c327863f2066376c855876b11e225a42a4856d1096213486a91f3185622d429e896508c6120c4068f41080e064c76443738a820d9620488b48027024c4b781eb085225f429d896509be14fc4ab818500260d8401080bd015613bc7668eb1109a1ccc3d88ecb0906526a0e6c7b91a75024e0e683730b5e0f8c04981cd0b5e114c2c2801b06ca141489394d48a0b1c8447743658e42004c90d88ee839b0d94049853506c2073421b80210026141432681b30175073604987210a6e07344c845378b4e168404984270cd614d40f585870ac2267c29b898913322334330857e8a6f0d8c1b083e7011623aa213c5350abe1d7c2c34093884e0dcc0f585a10b320d8c1b0866d01261d8430b861901160f9a049c1eb06e6109c33685370abe169c2cc80130042161c299864f017a024c4ca89870d4622da049c013084e14dc01081eb06e619b42af85870a6602f42d385990c9e14c41b1836107ce024c46089ad13a202ac7578ebd08fe05bc7514093a446024c45c46a38c7e02ac760466d8a6e1c8c00d858511de449c4a9801300420f8c22980bd29a914de0be853711f5109e0f584270b4e1684335866d138227c4330871e8cdb024c0d881b31156230c06e88ba8aff033478444278b4e168433585990b0a109c32784530cda26244cc817f0cc2384c47744278b0215ec2d385a10cd615fc477817f006619b40bf84268cdb114c4c4899901ba23322bfc5850b4e1684335857f08a6262435189988aff16142bf899b0cda27022bfc5a70b4219ac2c2857f13e226c4336c63f1c1515fe2c286a286e719b41b083630b5e0f942c084530b4e16842cc81cd11de23ec3908315064e001c335864f049a1eb442c857f06e52166b418df28f5b06bc45a41cd8036004c90d81cc8cdb0d841b185af07ca0fa4229801b00420614ace866d0e420734477466d86c20d8c2d783e508a60fa401081852b3a10244d680ab0b0a327464f88ee8b5f07ac3d685af0cda23bc3908995012606cc45b466d82fe19b22d7c1eb0f5a16bc2c28ccd0b5e161466788ee8b5f16042d780230036004c0108859116e036489380d72a7a1c84204899490b3006c01081af01ad1eb60f587ad1332157c42c88fb0b0e05f43af88b70126265242cc5350a6e265420488b68f5b26242d385a10e8a1984335871f9b8a370c4c8909486e70dcc4d6457f8c7e2432213c0210036035c1b2836706e6233c4cd89b1019a51aa1b9c63f138227c4470835787e219841a480cd103d0a962ae84c6841322d4204897c83d707ac38f83b70b4216641b1836106ae109c2bf8209054a0dccb28861b0c2e4ddc10b86e920563efc816868300ce23e22bfc3b706ae109c1b083631ada35bc2bf842706c60d8480c43738b4216641b9442783d60edc2d0859906c60ee41e28209121223d2104c2092b290dce10f870b0c390d5e38f83b70036004c046871f02ea07ac1b9842703d61c7c1b1836104121eb481083c502d205bc8348f651e6a087410b847f1f1e59041ab8287197e) (ReplayFast.packedGroup 6 0x940b9824b03922bc43e587a31b7a04342c284dd15ed05ce0478dd919da001c69481b7012e330402e93451b06091c0b943a582de016a1d1c05b000e34a41d98d5e873f016c0038d291abe0e7c6c183a3074a0ecc55343a5874a016a1cfc0071abe0c5419183b52c4a0e7a1dac0071a520a241438df924e633b21d1c3a30b6a368a1d1c05b000e34a46af83a507460ece14387fa874b001c18a832329d90e8e93c8d451abe0c741918dfb05c70b3c551405b800e34a46af83150646315c115802d00b60acc6fc828926e22a9c3e3867305c60e7c93c83a4873f0d8c54642e398ae357c6a28059242237ea02dc2e3000e34a462b822b1abe368c2f2805b073e360c6628ced1bf6058c44242e3863a0c8c1719279059d0b8e003822b1abe22346a28dfb0582315c02c8d5f24221f548c78dd90dea0b8a1cfc0071a52357c39283150e420c8c93985d7056233b436386cd050e1ba42398dfb113e37621b3c67b0cfa378c70083c51216362a039c06510c201ca10ccc4f079636e20b9c5030a2249d2039c07302e636f410c83630e4e1c842e9865086c7001c1938315049648f443d417380e636f41b1968d1aee001c0f98173189e0f2400381f300761c9c3908ca11092100c3e6864f0ffa17446e490071b7105ce1b38727063a1c84b3f81730b36511c32792f508065a2c6504367800e0c9c28a83150a061c841b34173873e05cc009803d0646144404b95c6873f01a40b94367886e51c21b1c073076a3702039c07300c907765b3866116d9059e5af8b5880e71c84391870b0ecd01960ee8dfd02ce36d4039850b0a2201941b184c51bde0d9c1e0865686cf344c70d831d06460f042048c6b1aa60b5c10f82c5156501960b38db500ca0d8e70d84ad1bdd01960ee8dfd02ce36d4039836706c6384c2f4806510124804250850b0a220eca032d20f0746354c0328fa51a250d8e009836703ba37f40b38db500e6001c69a87270e4a142c39085110be60d8c4768ad124ba16c470b85b30b9a365c1cf8803241e354c1d9cfa5099d0e7e01d91450f92018434f81ce86cf07746fe81671b6a01cc5668363842a354c2f880670ee507760b38db5000e34d428587230a2216ec6f783bf03ba384c70d84c5095a1bc46018661073d077600987250e4e059c6da8def03ba354c90485fb03820efc300807305b2142c39085111c36131425686f118022ffc38686b90d1e44d42eb8b8917fa365c23d847f224209cc5d382ef159907761df80071a6a16ec0338e1b28ae4a2494f41679bde386c285831d064614440ee8d9702ce344c26484b10766354c16b82c5174e0f141e38dfd1d2231aa0b3c1dd1c36059c9ba8dfc82cf365c03985e10de2162c0b38cf883bb07742fe85f51bfa0d8c1b383cb02d231aa1b3c1dd0bfa17d41b18d5308820d9c63543639c3637f43788d530a160c7419185111a26132416b84b1058a2ed4435843f0e19077670d80071a6a142c28881dd1bfa16ec1b1945710c619cc2488d13099249a41d98d528923386c0ee8dfd000e34d42dd836328ae21943e4836718d600b44244441800e34d470d8dfd0b76515c016894110d10d9e0b6807286c707746fe83cb18d6375403792671216384c33b8e0a83bb1c9c39285cd194e45da039c0071a6a01cc6fe844106ce31ac0ee9279188236d20eec0731c3607743878dfd1ad6001c69a836718d6354c11392c306c61f4c1e487c91b2e477c21fd27319f107760398dfd03ba11041b38c6b000e34d46208db5087e08ac446443f888235ac0038d53044e10fa039c4411ad6001c69a836718d60c541918def1c36141470b82b30e220a243418b8b1272220424883c11aa6365c6da85cd00e514160098e1b06ce31ac6f780071a6a00b439387250b9614142d895890bee36d46708d528a0b386c1b38c6b1ad637bc0ee8441000e34d40e08d530582220449f8287078e33e49398d96888335ac70d86f51bdd07761b38c6b0b3237f422081c10a0a36d403980071a6a35ac01682bd03ba385c2eb8d970792174470583b302a6344c02b863a8b3311040e085051b6a01cc6b580071a6a0d9c635802d0b96173470b8d9726e21f343fe90071bdd1416009844103820d9c6b580071a6a1c9c1938725062a0c8c2828dfd0bee16c42e585cd0b92579c70b9689049a0a245784505800e34d41b38c6b2d223102220c31d06460b3a1b3cd6b064e142c18e83230a220d9c034806d00de01ac1328d531b6a344c16682bf1c36133cb49436786ce354c93c850b0a2213146f78db5081235ac70d86f5095a2ffc7dd8acc8813004c0e087270e4a0efc1dc8dfd1b2e17dc2e685b086cf37bc6b581691a2610246da837710ee1f4c3e483668813344c0f48def000e35ac28585111c3613242588fa104464cf21b3c0071a6a0efc1dc8dd51bfa365c9c3890b193e46247054363863a0c8c42d436180260944126809722e10906009834b046209d4875948d03060c4caa680252b6a55e2104c31f06220ac20f5c0130baa518a0d4c01304824c220c8c11b27ad024e1749346804712e483240218d6a508200dc34d2995004e2048013035a232c1b0836712ea006c4c281a9282a259200dc01306c20d9ca0a809312de004c0d6872312ea05f42cc85ab06c2259428e81eb109a435400d8505116e43dc4be86c50ede255c0c8869723e641342058ed08037))) (q (ReplayFast.packedGroup 6 0x1002009c0132bbd166600994a88b17004ca0d458980262a6a28ac0132269056e009815a8a0b004c76d450380261b42254c0132611128600995668923004ca2c447b80265342220c013280d10fe00993128813004ca2e43b38026536a1d2c01319dd0b8e0099462859f004c92f42cd80263852164c01322c509be009943a848f004c90942278026482210cc013239d07f600985b0804b004c01241f1a2ee1674200417380ae03b43d4845482cb158c3a9413f8eca03aa061c06f1a3d01ce290854d11ed019e231852727d50196021838e80b7019493c80c3027e019c032805b0c0201cc2ff81650026144428a80070a16140c68d817303821c9c39284c517fe2b3438985d70b6207e45ad4173800e12b46994165802601cc02d80650bfe04fc03381c1000e1c9c39283150a161c8c19185110b7605942eb92730b620ac42ee8607098a21943e48173154e2e345c481cf03fa00dc5b986e119ed05ce009805b0b7601cc03285ff00ce1c9439381c1027e05942eb85b10bba181c43191ed10ca1f2493980c302e607c494f8001109107c66ab828719c505ce1238d6882cb004c02d85bb00e601942ff80c3027e019c0e081e90c02001c3938725062a142c39183230a220acc0b285d30b62177430384c50e26218c5ff8acf180a2e2c8f6855303fa0b3c3f58ba9095a0d1c164416580e6016c2dd85ff0186019c0b982cf087e178c920886310d247b416a87eb02ca058c67e41658512476c686816518c505ce0038323062a01cc159806710f62bc2061c13f00ce016c03980071a4a35742dd80c31b3e17fc92088650f92477c675927305c6072a09fc06700ca016c039813f1afe49e40038d250b76367c2ff8226827f019c02d8073018605cc2dd85ff027e35546b785e32482219443188690f9247b416a91df0fd6476c66f8cff02ca311a09fc5ff027e355c2f185bb18c249042c58c4310c6336c0b291ed0ce904fe2dd86fd027e09bc63081f1043109be2dd8c4b044f490443281f18f92037a09fc13f03e1086643294571b6107c68b5826e827f45ac0f886fd0b761c94390918b24820a0c432914500c211cc0b78cf50d9a174409f4173800e145428585030a22346468d85e3000e345437e8c610b1630ec0b78cd6818749e4032406780ca016c033805b00ca030c93c86011b3e59e4b4c40c387960efc93c8c4b1b36242c9464067a4f25a12032c05b0c0201cc0328007064e0ca418a8323059a089c1d2821902e6019c2048c3b18a6318c1e28c470bae49cc061886d05620ecc61a4409800e0c9c194831506460f2c1e48d251bca35fc2eb9273018621b41588ceb0767094c1438a8c82e735741e58c4280cf001c19183150d1e0acc300822702e630ec144806682e7001c19183150d1e0acc1e58d2505c605ca1d2c05b0c0201cc00382cd044e2ae21b3c54d22b50b3602d860100e60194003822306ce0d8c549831d064605a416680070c02088c300850b0e421c8c28885ff09920e943898765156a2ba457186e10b0a37421d2c5110a1613241b18007062a0c8c93982b124c61b9c3918a8f15322a5c54686e1048d0d9e039805b02d2001c300822306ce1c8c569831d06460b34558850b0a221324b408acc86cf5a14926858906cd0e7e39285030e42144436386590bae1262171cd5d05123792167cdad0512355a0b9c323063a0b3c6ae8d43154637a20b3caf90c7e2bca033cc6718860c7419182e3187d016e02d80670e421c940328073074a05cc0038727064e0c54204839f02ce17342e4824d0a22140c24b80070e4211041d9847b1a4a34c468c83c711110ece2888503092e1c846b383b3111111ee5498a8d051236341e38de48883001c6218c3b28fa318a0b3c7250e4e0e7c0b385a30c35059e00987250e4e0e7c92895890b6217dc0b38363064e0c742fb82670e4a1c9c1cf8a8a82cf0c9c18e925104ce1c8439283a502e6001c391937f02ce35946978de31c1a07c46c5439f8026573c1cf44098e4227b403243b39aba35541e38c42874b004c00387270e4a0c5419182b32bce1c141d285b10bee088430f43a58b465852033c05b00e601940038725062a142c39083230a2205a40b782b1074a00f494884c91d22019c21f81738e0a44ba033c5110a1613240038323062a0ac41d9817300ce367c6828d43249237a20b9ccfd1a6e35a49248d5680cf0c7419182cd0812340467d8d0f00ce05ca204c4091aa236c42f8929688130b0c2588b748767336c6758cd919a633dc0318172874b001c1918073062a0ac40328727064e145428187210e46144412583b5074a0ecc7a584990812172c21f8af115ea0dac6bf8d8d0902337a21fc007087d10263908727076a102221fc43f1a2a34c41458cd688131c84392800706460c5415885110a061264366840911f210fc5788af906d618fc6c3443fa3f60a241478cda8813142c390851112222cacac4863f098e377c2548b28876b172432843b38a061444285851522760c9c18a800704960c8c03982b100ca1c8439183a51e962c8c5798a050932568c58f43a5887a10ec2e68043261a16149d1849a874717dc10b94ee873f182c9604247800e34cc1438cf682e71bd48d9405b80e6019400383150646357c02d839f2b42088c03683a3074a0ac400980071a5233b401b8327062a0c8c2888169010e341c07c8dd901da) (q (ReplayFast.packedGroup 6 0x2e269ef8616927f43543d8948f127e438a5bac55d24ed2dce1648025071212625b6c6c11f0d2dae02490e096cf12c46ee4b5f80b614625aec763075d2d6e1d691790b26002c1c84b598722261a5a2c4b11ed52d061c7838d00164d0259fc35906be404c34f91f895e703345794b3b86360702594c459084d2c8e0ae959896371a6c3a94af98f62517a56dc27505d2452a54bc37d152e1a3c9f296390c6e239c8e94ad58aae0d6c1ae86610891247e48f81b11191247e56a8adb123e2bde1a981c095b72b6c4c14af386b60d742ac8af295eb18dc4cc4af3a1ba4d6a40fc661103d2bc6b08943295b7156c1ad835d15b6257422588230f8a31b2572d383081d2b8e868935b137d2b6e066895c95ab2b544bd49398a6624e256acae30e3605ec1af835b06ba257456a852f15b52b8e2ac895c95b70334407cfb5101d2b662af87610b0d2b5e36c8345026a362256ac1b311652b462938ad095a71a5c293848495a30d641af835d0e361a5c41ed19110792b3e2b29392805b0b140164acd892206aa05fc23f017d2b2e066819b22ca4c6a559ca8b156345044634aa78a562422551c35d06be1f7254dc34b1efd2a661998c8e952f14e4a4390e301f62264a7d9284952b19040fe4a938a6a1d0a547d6032a11247630581d30f6e247467482350d5207f2546c4232b952a2e28f890894b34d4435d938e9413012caba4a05862e44324f8c60b0c122ae2147c7611251073e14781ce8da31a0c376930a839f537c0e7401180221b42303c0110c0d222600888888caf004432b47a380221e8a47bc01111ed0b3e00882ce84830044120436180220d820d4c011035127b600895888027004400945898022162228ac0110a29056e008815a8a0b004428245038022140a254c0110951128600884a08923004424843b380220eca166c01105990b2600882c884df00441374219802208620fec01103f90096008802493cb018c95549df8902268e01b89a293af15748ae49d1910e21124e6c51f100d27262908574938b475cb16401f86a6007a4e0c351037d075e0eb91e6937b304464a8a4a937714fc3a149b980da01042ec88b4936b03b402e877093630a0c61e49ad8e6224c24d4c27b2815262e03d898a934703b463a49a184fa0b420c3c5090a0e474c0c39528933f05f42b1846525d2441a4cdc4532a29266619f95fc854f0a9c9a649958ac61d741a9875693230bdc351498f8ac6263a191c725064521ee1a2887a8e3300e438c4933878224ca4c7c15324ed262e003935492a714c44a9498980b24e02485c53b1215055e2b28156930f14c493749858a7e58ba193c319064d16ae3b08da8884310842d549818c8a4bea4bcc3d924e125c60be918692d70cbc769495b823e57ba4a7c3212a0124be2e495b887670bac1d9491d8b9253ca14cc0070531102617b9402864f0c9c204490384fa1a32474c6b3292122c608e87328b531d740f7459ba63646ecb1641c58d660cfc08e91cd2502127491e873283875364800819283831d7c9b341bf8e42424a00cc0ab2949004648e8903037e00444bc81c12be60cec4588a210a5e213400c896b0aea256a0e0c637002225e42d4859b0382070c0df864f11d224bc125830d0676099c458865b144221c433f86012b42089417c808b038a25c2497c0a50172529445845a386a60caa0e2c605129d0046008872112060cf40e28a1f221507160e28351123907162d18903067a00440e18721038a287c19583531239231e1978c94802306cc008401f8abe1d62008c011003e24bc48188c7017924be0e181bf125e240a4bec2f12ad925d626895c092230bc4488493f8d1e24fa4b7d4090b0d25a63b091d092cb0acc49282b092bf44f4b1543258b8a1a0c240828f29be0c9243dc13510f5255e636952d2809254e2ae8586928314842b8493f81f65132399c5430e65231e326833d2be5168e463893f130100662d485a30382006400f81b1123a035c866826906a619aa49fc0dd12b50bbe177893d8c2a1c4a49cc4530b0d24be19e824a9243035c465491182a60b4a485c6b321ad241e2b1927691f31db48a348f7869608c4135817d06760cac13d827d03d602b4059802491db1b0499b48cbac2638b40738e9c916f02ac50743dd88b611741ee843c85c709ac1718264913f24cc72f488983fa181c2f983e4910b005400580bc910304d416d86d9068a439243dc4d5299921de091944c90db09d417482b4885310a464a48638aa20e64228486184724db242dc543021e065242ac6690ea917a62a485e882af11b40ab84c890931934967482d8a9a202628e88872025200e26884630ade348424441eb8462099488481eb04951fee31b95368fd7074c11886370f6d1ea62b988c308191e8e2a193f91fc6195c6b047938f624354a4790ef0e591dce3af876586721cfa3a9c529020e20b2016c02d00b232e43c946e78abe19c2368c089010a009233dc73f0ceb13f43ab43b18b720164b5083b12cc50b3e2ce82eb04ea167c2c982ce8caf0cf4873873d228e190c0fe44558be648fa030c5c708aa480c030463b80ea45e2303c6290bf207f22ffd1e123521b322f8d66105fa323a2f4c51d0ae10246a47809119a10c8e1918721062a001c15886cc8bcb03341f88c548bc7157479545bb90aa12e496645b580924e141ca85b18bae1d0a2d5c62b0136) (ReplayFast.packedGroup 6 0xa52170c6490e850b360a68906838b300445981c5059a14744b142cd859a06b42a6871d06be0d742b9884b229e203456a817b11a10b364c182e1104a071420782cd06b50d663ae816527f217e431442cd859a22e43ae8d3f1fc64fe441585d10d4a181c8d683590ade2e2c4a1456f82f614745794359936e13444d942cd859a22241ac83a70c5206b4466817b0a9e158c2b786470c8207f446e846b0e6213240a088da8c530cfc3ae81650a0618a43d143599036247c22b82cd06b235c42b7854f0a9606b4468481b9112190440d88dda3a205941a98c8091134fe440dc75d103515be48f8359133a116c6ba857315462132206c33f0e66216c08c8024859b0cfc5d5840d07020f4416693f90eba22e42b183a90ade0ff420f885b004915be2a1872102fa10ec28c846d015d0b362068bab083a15bc3ae87311172158c1d382cc8adf4e143998bab0c821074206837f0a8605f47f1856f0ac60e9c8f081fc8adf10341e988b902e21c521adc33f0ade22e43ae8fe327f20d6c5d584231b4a140c304871502ea0faa1adc35906b640822b7c88911ba103619f856f1b4a103439948dd91ba0d641ad901891bb222448f845c9113237c2b1891f11ba2eac40d875d27fe3f8c9fc81650d6218a422d888891bf158c2368147098d237626588db82a202bc46bc1630e652356399811b0d96191c2eb94b0816b174436540af815e02d401248cd919a235240dc97309be258a3d4c5cb0b922662207c9ef139e147426889dd137e1e3432d8f9d124d0716412840f103625ec19f91cd0c6e16a435981c5035a52444d78a870f51206e20788250a9a25ec19f91cd0c6e07144aa87a986b20d7428f87a889c7230c8ea440f904a25ec4b982e1104a235c40d84e3023a441c39980a5081e25541be8950881f1534207481b9036235e4b984d912cd103e1ac835d0a3e103c464c8c30ae5206e46b81ad220e0e1429e811d2886232440d812d02a2051c0a9802511b626bc4e6894a91b7119408e853d02fa1c8c2b1851901361ccc4d589cd1291235e88394910bae047446d84e313d2235c4f548dba20e52442eb811d1326265c46bc733116257c240dc90713051e362ba881b0f1920960d688c90a9e1c6c290817b06ba0d7c41248cd89be236a45cc8b913b2137c4e148b989b213444e5482b91ae134446a4825901a212c415456f809a49cc9e7899885c30b8460088b3035a23241a488b8881b4e144cc42e19802233428e8963119a147c4aa882511660b842b7840d12f6260c458c721133e22c2466c8b306be0d740d688c902f6153c99283091173215c4ae41298a8611943608129093520962b78966881b103448f89d511be06b446b440d9802103460089730a4220944228899104220ae4e4895c904b209438d85210ac61c8c0be835f06ba24b44b1846502524c744ae80a50a9615d499288cd109a0c044aa90d528f228f2412cad310522254930830115a2152c4ae45258ede34fa170c8b30ade247c170852512f625b4290871b06be0d744158825119120ae290932d0cb625742a588b88a4b15bc45982e10a4a27ba412c17b0a9e4c92292c91f13ce103646f81ad11c50b8620682e10a4a26bc1d789188a4b0cfc0f7891f12c6149428e896c8a4b0cfc0f789631fc61a3c48f835906be1214412914f0a4a05944ae865b12da1e362a589048a4b3f8c347835f06b20cfc0f78963090a209c4268d3f123e275446e88d6881b1d744c142e1867e247c1ac835d05c21d744f3851f0f1a274c8e686370a4a10323c6c51f06b20d7c1ae8525081a18dc4cc868f090a3484277452590261e32170c403067e150c48f93f91fc607bc31b868f05c214944158d3f1226235c4ea854f17f920ae201852506b20d7c1ae89d3090a2a8441549138d4a17441ac835b02ca181c80d490586b60d7422448df8a9e250246cc355018920f62a5844a8adf22cc48f896d120a25544828549107a147c46c811d17560d641af835d0ade35f46bc932291b3147c1ac835d174e1cca41ec8df107a15245d4871b06be0d740d6856f1192212c0bd880c907b245446f8ba9123e269448f81ad126a045446c891302f6155429e883c926b247c38d835906be0d740d688d902f615545724913923e02940ca833b1225245646f811b023a247c48a89c7167e24d248ac11d01f62ea42a4894117fe15241ac835f2465237e48f835906be26ac4f185490a3e237c07d811d2466273a46fc91f13c6300c48a833b032a14f40d689cf15c6237a601c91f13c6147c2a4835906ba2e9a5d4c91f0a4214ac4d24525923e26744e385251349267628e851f133920f648f89c7107a24d2482c905180215245d4894112f52ea60d688c895c714740bd854917520c242b78ae310952ea628e8ba8928305ec1ae835f0e3614843ee884d1281300648f896c967f149c59f483d8e360d641af835d0a4e1a7c41e4905923e25b460089630f5a2412600c51d0a920d641af856d109a209c242868f1f0e24125ffc1ad11a922e61ad835d117211225d4c5491751257e290895f10892ff61ac835f06ba36546c89324919b0d641ae851f11992ed63b580ea97570cfc2a185b50e66013461b83950ba626625d4c35f06ba4c925d3c0a5119b23342074b8d85e21c42569c35906be2b4a579c35f06b60d7457980cd0ab20c24407486b858a21aa5c5c34515e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1474af68be5017219348848b4c93570d9c5168e07069215342b58aa10ae2360442690d517b22dec5a586d7108a2e644d58bda9543381c51e4a87832a22e605688b8947b2f6426f8bd2945b06b419d8a2d220e14f43d6811d06d229b40ca851f12120294426881323aa29ba516c1ad14c229dc2b58a7113c61474416943914f2299c52d89ab867605f4118834b12a21db47f193f90c921b2a36ec76d119d0d9e1b386dd0f5a0474a48890b0d1e56cc2a68e070ae62dec5168bda8dbb0d9c5508e07147a2a1c1b38aa11c0e2dec5e98aa1069257040968d81277a23fc06480cb018e381c416942b0bce15ac5e2895917b62d2c5d5823108b6408c32e837106de0dac5db94b5081a063c0568f37135604045cc877d0dba2102550c5210a3a57b45f2884916992a1e5bd8e070a9a2f4c2b98b4b109a212486a901317b528f61b38e0716f60d9c70383490a9a2f4c2b991bd09ba212c426865b176e434486a8c6d2a72404c5a580c7025a2f6c11894b5285610340c780ad0166009423680f9062e4582206c0a308190d9e0d68a6106ce1eb408e949114da242c347851f121229e4516c84d06624eda1b3c1ad14e214741b38a6f0aea296c42690d51092404c53c436794e214745368367121229e4425889d229e296c1188a2d068e299c0a99623135650ac1cb80ad14de028c1f88661018e1132516d3b914dd278628e89e0944309ec0df49ef815a00924f5c0dd178927a65e78bc720262de2271ca8309c615d24f3c2310495278e53884df14ed278628f8c0e93bb0dcc2b943678a4229c41b3901293b3119429c8d2a93ab051c012435986b2132a0c8c33b03211e063c0859093a70cbc8b649cf84124e8415b49cd81b6232a274c54309d1272e75e80e31e05271e229837d07cd26fe270869b0e05260e23b89bf13062fba4dfc9bf08ee15bc3af83af162107be19e81ee938707fc88749bf88ee15bc5e48b4f137e29cc5ea835715ee2fba4dfc1b108ed26de4618410936b26040fe447788ee2fa24d5c34b05e206844da48b98166009223bc9ab117215bc51694370a4615cc588884d067a1ec423b8bc9075e19347c3876d239a1ad45ef955b16fd11de45c8a2d0ade11dc5ea49b5881a0b44059827b004926ce0b88712935f150c08d86b505ee58ccafc873293572c4445c8a2d0a462d3c2b7833d158237fc5ea857508ee21345e487b10c9a3e1c48b910904de02944cf8b7e88ef148c2ba884b109a1ec4409854b0a4605e40558c95118e526ca1e91d507e20c0c5bf8637101a54dc23b8bde934b074c92744e98e7a0d4c19f817d0e4253243ae89a51fc64fe435286b109d212a421f91ad05420a04b008732934b1d747f1958b0d4a269239ec75d0e7a439c4d2c4a90ea922e62b781ad14e6153c5a78ac1162221245e48df5109643448a789a5068a22e2004d245001126969ad8bd491732e7445c8bd492db192432181fc8adf2fb42b78b1092c72fbc9108b9c8adf2d3c2b7896303622b045398beb036628b44918bc912da22843de89a517de084c9e68b9c934b2f542ac80cd2a3a066c5ce812d02aa07d417681a91b7e0c3c310496da1aa445c87f833516fd258e0d88a7312aa2fbc06e8bd492ab0d4c3b093668e57258c597456f92aa06d4588895517d229cc290854f158215cc2b7884d05f243544b68bc90c7e59ac39583310d1e543c5bf497ba9d645045534955969e15bc4bd8954933f0cbc0c6499d910a48524cbc3890939260e5ea81b101ba29ca4b3c3330a5e18fca37929492bb052c469898c922b1df4420456f8ede259c5888be90a4215bc539854f130615ca2b7cbeb035a28b42b78b7f21fe2264410895c8adf2fac48a8521066a048c69f8bef286e15cc425884d113a435486c90e30ade2e724c9c57522ca54724c1c84d21aa06d44b6d49f0f5a25b24bdcb1117d214840d68a2d12f60bdc5ea8b7f0a9615d4ad18a99109a2f7c31b87b121aa3344a4790e3014a03ec3478f4892f706b45168be90a4225ec3b594370ae6213486a956921c525ee0d68a2d17d214845ea854b0aea2a6442686370f624354668948f21c6029407d868f12f62dfc8098f4917bd25ee118835102fe0cd49c5949512e712a4996496d96fe404c5ef496797d22f2431f895514e6153c2f880cd17a925565e4892312a925963dd901292c72cb436b8b0092bb14842ba8bd48ef31de441f491597d62f7caaa891492ab06b451649518e4a467a4a5c7710f8d252619a82509287237c98641c5838a26d2048c1c501211dde0e2877692830714abd4009838a00223bfc1c50efd1dc60e28770907f071441f4841838a21022c8c1c50b211df60e2877c8eeb07143ba49358dae2ec2496c559019a10a2493d37d103e207417e8cb0912f14cc2298ad88b4318fc29593f51022205444e88970b424ee248fc585207524661b48484922b22fc8ff4913814a290a482c3312cd5238e13a8dd691bf003c23848d1866a074c13a8964919b074c51048b9846205546a3865b018e4df2459c3af04aa3e1a444d261227a4ff2415d2dd052d1e3613a82e713c10d7e1c0943286bb120487141c586ba260c0e2835f265a196c60085230f1a2572412c12d120d206e29d91470f470c348e846298bae0e321afc1c5030a247c0da435d980215340e2852306be0d74a2296088adf1a3c436440f88d651521adc27305b6) (ReplayFast.packedGroup 6 0x1eae72d80e51dc90d9e9c7824e837f0534acc856b037e55f422e814d2102233c3b641bf939a01842b5845d06ce1eac27781bf109a05343d88ba916922cd44638a108f5701842b5845d06ce06fc26ecb4709ba2d321b3c56b147e2cfc5d8876b153e15342b99081109a13743d890d517162f945158b2f0c6e2a6209ecf67094641fc265836724f204f47e787ab0fae27924e0c23113812ea67c3864d0a7e50acaee843b016e43820dfc17f04620d4406281bf175249e448882bb0b3e055c14048bb8eba22ea5d8c8d9265a4bd45d4c1a309952e9e5e680ab14612e7646394c7020e2f1a5c5cbc717ca25ec5154b2f96fa2f945158cd112d62cba59fcbb9144a2ddcad18bc0953f2f9c5c38a9f14692cbe0f980a52bd52a7ead18bfa950f00ac7a349cd829a56624d3c56b00c206d24abc30d269d24860c089a690cb0c3412542e1867a1ac417045a3867a1824382896d0e85165e4ab80b10049120e7e782bf1fe90f4e39182310b450d9e7b384cb20fe0b1493c8fce85ab0cec01288b902320652059c5930b2e165414091e280c302cc19d80610a7a049c483811d11ee02b40ca42a78a9e5602030c0b30ac60cec2b581ad07a601840a8814702c622e49ec819508ae13fc0b484c524ce3e744e6406187a60d9c05981ad0ac60cec0be856b0946132c56a84c9150e49e4235846d0016014c0378075122224849ec819502ee115c1c782f905ee0a04153870b2aee42047b5902f1e7e3a040f9847f078e0182153c72305aa0a9c61e823f0e1a0cac1a98751246a2a7c5978a5b09ba03345b242d58dd207cc3ec870705aa3d5c7df8f31204a21ac81642d580762cfc06f84830f9a1f242f082d510ca5a848ee8e74967f41fc73f8fd321120f1c1d847d9a10240bc79f908b0fb23a02490c0b306ce132c543807500de0f4c2b5845d031e232a307cec50a0339fc0708f0c87a70d9c05981ad0ac60ceca5a8a87028e22e40b193d9032a05ac0b484ff098a465c28083d30e26175c49083948a0302cc1b381ad296a2a1c0a388b90676058c0ca91970a0205a40be83ed226e183c59f8921801a248259fc1470ac623dc12380a318ba036c3ad847b2aea092a543c1ad0ac61c8c19d817d15aa1324a158a8708d611b445c81950232009412380a318ba036c3ad832b04c224443c848cf919e132a241d089210e3ce481284830b861a0c0e748cfa65a4bd464543678166158c46788d724ee0d9a597ced51dbe38b49038f0491ab39dc73d86771cf1176613f940a86cf233c59f8b2f11ae02cc2a185630e4605f446a85d901720d9c45c94b52af9216e11282fa8bb32cbc46b81ad0ac60cec399885b02321324a1584cb08d62e2c2ec8247081917661d5896d03fa26642ec824e9717317406d875b0cd225b488448d782a2051c45c88d691ab233c59f8b2f0166150c2b1872302fa15ac46a80b908b60d9c45c84cb00ea01bc74148d5835a158c2b5873302de2e2c264846b11aa116caa148d591aa3e1a5c5c56b01b6212422d8b4f9cea039c75e4b3f919e150c5438151023602cc2b184c92856132c23583ab00de25b4009817727f208d4af487510c692cbe32193911331278e3178c1a919f02cc2b1833b119e14f4093811d032a02b447b9276919f02cc2b1856b0ede233c7cf81ad0ad61dbc4f18a3d165e02e49ec949f02de19645808ed101ce3a5a597c0cd0a9e15ac3b78c0d08b615d4787884b18ba43448a787592a3a196c9be8b96919f15ac3b788cf01724f640b79658919f15ac467415f82be05640124b2d81ca3c62568cf4f15a12c065798b8317ee1a7c5f14af3a4862e1434b8b7c95c7588c93c8910950f0cec08d9335150d2b5627f934295a718d40fe4ad184ea0b5a566c64b0c8a07f24abc95700492b0635a8f86954f0e9c30683e485531c341548714853b001c14e4aa1a856028a540cb53218a2ce2516c6090c1e07f24f7c351159927860f8851893bb15d45ee49d59d023c3c0708ec693570e1ca184957848e3472094c56501a204a424846c393321924321851b03f91a364b689988a3711ac3464367803a04a623690a881670d9ca4f80b30a36148428f89e10252304228dc1ad06ce527c4d580b386ce4cd408d949f0676255c28d8195015a02cc01295ed02361194a5a86c292af0d9c99a811b293e255c232853d024e4c7436180ad296a00924abc36713aa381c5a5836713ba27547039335293e05f4271895710962a2c5e249578766434444e9539025a255c26549dd86ce275470383490a9a2a842b895c1109604b444e8b4b01262f648628b9893ab06b4484884b113a275452d81ad14de05f41d9955714cd2756484884b113a06b408d833b02fa29dc8628a6704ea0ba44369517064643ac52d4957911a255a271c23121f6138ca7089ee9193054c04944e385e6074c041941c86cf0d9c271851f11921eb45e848c98a3a2f9a271c367035a0cec4ea91070a7a1eb408e8369032a0294271854f17a22f7446491d489c7138c54049d586ce2e1c5ab8be7035a50944ea884913ba2fea4eac1ad135729eca128bd10ae6212c868914f17ba03341f8951d08962e941cb962291ef05444ea439faae6223a1b3c367145a26ac88387ad023a049ca4885d7073e0e4447b8aa38a3e27aa47bc54d1c0e15cc5ec884b21a2227463690c51696031c5cc94b511ed26ae19d89ab0a42)) (q (ReplayFast.packedGroup 6 0x15946e98231066a504423d82611faa24bc12694a700c6174c3ec416d82ba4cd4094844b075e15ac03081b5027a0cd41ae84ef1bde212c44e84f302da2a0417492b9069a544cada9523048d13ce094856b00c234fc0da435d947e28f42ba884d0f6243545a684df14622fdc1ae948e889715ac0308129036a04f469f84f30db905b65f38a3517f222fc5fd413d82da04f40ae416d8ad601840ae816d0b7617b40da416d82ba51fc094816d0d6a169c33284ff09fa131438683a7075646020b6c06102da1de45e88a3512462fea0b6c15d00c215ac2dd4129825205742b5816d09ba1dba0b6c12902ba15ac331816d059a269a09ec0610ad6112c0da4129825204f2266c565029a27ba09ec56b0eda05743b586b50e4204f44d3856506a2523417b814d291627ba094c129027a15ac3b7806102ba1334118856b036a287c46c8703290904a60ae813d1f3a51fc25481e104620cd4030856b0252192c12644f3984628f427985748fef036c2cb4779947e15342b984f3909621343d8881316962d3450884471691137629d88ec85272d2c0668a5a827b04f42b5806102ba1db40da88d9143e13cc3b6413d82ba01842b581b5029a51fc2dd82f70ed61ad4149815d0ad601842dd876b158206d44e6814d032e117c26e813c8ea70cd487847038ac6192423d91b88d2313fc950416d82da1daa332c96d1a2d17b6367846b029a132c17b8ac10ed61c4438a86b90bea07f4338898089e70d54391814d119e34fc279876e8b7717b40da44f3829a0cd49968ad5099652d42fc92bd293a13ccb024545a4ce2214128429395aa0a4a094c2f728fe06d450f8723117623642a2932d0b7612a43338129023e52522d1c465098a01e493b416da8fe211ca9b8ba90a7625b42d183a72336116c265816d07d5198e4ec815c89eb13d49fe46038bea132a2f6c8d90b77548c5c9932d029a233c26594b50bf2036412392bd012e2522279c29f244d13367c386bf0d5a3002225c35104624cd417b814d018a124408f94a702ed0a4e2d18712802714fc00941bf8a960fc4225415d837e01840ae8293099a180c27985230aea212c42690d10f62231ca6380fb2a5629b4703951d17a2263c5cb44f38a9627d40668663179216ec232856b09e6147c51385ed0ac649dc262812d072e3152331c0cd0a96198c42590d111e6066c4128a348cc715d44e4851f1466569c513460394de28a42a78523285e231ca638bc501f654aa2f6d51f04aa0eba266c9cd052705740308293099a152c2f685230aea212c42690d1229e1ec4aad8bb1165e0334a8e8be70f162e6c2b1812d17a917b62a58a2b13ea147406685bb9c0e15d4153878b146a212c1a2812d0ac6453c5ea8a1a899b2f4c5378a290a3a582caad429382ba01842b585650b76152c26685ed0a460cbc2ba884b109a453c3d887df21aa556c5ce818d17c6029487f814d17ca3e1c32689470d1e23640638bd5173609cc16d9565052517b6266806102ba16ec2a581bf0ad628ac5188bc90a3a4ff426f884b109a213c8a788270f0a2ffc2b283b711b2031c2f68c0d143517b634d88af05b61a4438087030bc24cb432d844f26fa180c27c83f51082122424287fd021247c2266c06102ba16ec2a5856b0bda05e4291832f0aea212c426914f0f624354a63955b173a063407d8961014a029c5ef84cd0fae2f94396868f0d2a1a74142866317360bc41b246638e3a0d1c47a87e90cc619943bc45ed80c205742dd854b037e28ac28e85751096213444e914f21aa404c519890b1176286caab8a348b772f4c514851d2b46556c5ed87b1109a16ec51e8bd90ae21a6c27a87528b7722ec4848bdc82bb06fc0308b7b1432152c291857310962134868889d229e1ec42dd8b8318062fa45c287210a76057453080cd2a3a066c4798b71025a17b45c3415d88ca2dec0bf85650a320fbc3fb8b87218a2dc4a89815d018e2fac56747f788ca236406387f698072dec0308a190a46152c2b9884d0f62212c8a790d116fa30146014c0d82ba2f52602cb7b00c228642dd8b83117e2e14291854b0ae6212c42687b11026111c5bc864d180a2a923fbc83d072e1fda602c14d0aca567c59a815713dd16ee5bd80611432148c2a58573109a1ec40df85bb17d22e1419e85a9139a2e1c06e8a6097d32fa4a758b788b772dec0308a190a46152c2b9884d0f62212c8a790d116fa16ec601ca61019a54740cd88f316e204b43eb85ed8ac62f522ddcb7b00c22864291854b0ae6212c42687b121aa453c44e81bf0ad62f7c5c38b350b76242caab8b708b770d4437483b7170a0ccc396948f09021a4c0a680c5018e2e1c3b586612222555c7b984510bda16ea223c52302f2152c64a80ab07e2526c181844723a930062548f9c97ff251c36e4bd597aa4ca25fec08b2b7922fe8ff84df117d2fae1cb883c97d3547c492952a92170d34a89815d2896132c063942b15aa11ac1cb83a729060b84228896d03fa0c7c32d8634899b0534485864d0a7e0ebc7c382e10e0e1b3c2658177099a52c25efc8d9018e05349968bd58996196c1cb8450979328645198a311452503489e89c8976329c4530955b13e92ea6232853b067a1acc48591cd1f0e42425c5c5210a4628ca59fc5230a3a28aa0dfc0610ad606fc0da4b2f94e2381c5e94a9f899213140a892668faf2f9c5c3955b1469) (q (ReplayFast.packedGroup 6 0x6b45088b6d16aa0ccc5a9852315d62f542a4962b111221345a687b121aa048c66890e318560294347863727122a725b6cb53035a2844291856b16da2d5c4a68b4d09be50e400d8b3896db2d4c0d68a110a462bac0308bd51f0e2db4aaa962b0d1e2d3442782ab0f0a03ec0ad887516721b6461086ff05b22a74300860503a650b45a342818d160a0264fc1ad143132761cc905099374b5c9964c99908e048c64bc33505e621720adc33505d2056a649d2d12c11324642685e8991b01845754af98a422a642b98637109a2be4a584c87abb6136426b8bbe92c70ecc4b14c7f89b231fa241c4831ecd045e0d1811697671b645d94b07866a0baa0adc15b26411cae374872b0db22c1a641d0b320121bcc85248558a7e193442a4c8181461412119c2331a3931fe36a8d8098f3148c28f8a3898eb1b846ac4c7381f61a3c22148ab85ee22aa33dc3550cf51d3e2b18f9d09421d3a638c32704cd2dce29c8b7298df0d3c1788c6b828a566a633c2f102ed318e31b919c98c304a473a4c5f861e4a8a3c8c791023a0d041954129825230ca62cce772b9a0efc7354c57809a0e42629d30125e21b32317c6490d7a2662113c62f044d31466149176982f09ec08993ba980350cc03c83e6935757fc25448f9984a086242ac3392c6623e224fc53f05d209d424f878d2845127e1a986bf093d1f7e21c843b07120ff4012474faa3e2a7a25fc6bd1355127e35684a923322184100826e8643261429f87210cce19a425485890432119c8da874f1376127c190842c881f0d4c3ae958b10aa140c187840f095221840fe440f8eba1a948df401386a6158c3ad86690cce004c1378647081e3002185c64700250b5e96282d6808f0cfc2a193fb008d066625f91c9033108b63ef830b045a305a627c31f04f20b8a625c2370a0931261f88924988f1fb42c84c438eda310a4eac9d50c3d19d63ae8674982f0cf460b4c4589962b543039146840f0d3c8cc936b040e1d6a088c111023e0092621d3f9275e3f8a620c2f9225530fe09694fc98771cc4884473d8eba1ad417b87108ceb0d4c33a873c8f771eec95241bd88c6135458d41bb837606f43f449c58d320cc44e24c3983be0092605c3f1103d24962a894188f27156c0bd871d1816380a2d3c3330f2508260e990fb0b4e24941044c2d985a0eb260fcc1f2aa530d61c8800d001607c2619d02520ee0f1c73b4c31867a19240eb4c2d8c7630a2510c2310696288244fce63128a227a614c5f924f209a2612c3ed0bea0f9a60ec3a707d10ae62e782b8812303b40484c1b82fa0cec1e9426d8ec209b22e2c12d16e9073e2e281ce87370e6c1ce891491c708dc01242eb85d6238a60bc24d2ade1d0a60ac2fd19292b4640683f1161919ee19a86b50cf5056e0e98723066a4ae4119834f03be056c9968ad119152ffe11b8bfe982712445e44beb863e0c4415a4407814a101c5f54c0f860e2dea606c30717312fa651483078e3a0fc433091112772112425983070fb90ece91086d517410ca61d9832917d1302e230880c980b2bf4aab8b0c980711aca3b49cf819a273a5ffc34b24152fae9fb873297d30bac1204bdf8a3e44fa52bc38309391b4e2a686d30e8d18ce3198400840f17ec103491d8c7e295a319c6330655200e2a58df482e7091c0b942cb85ea2472155c549100508161658204853b0aac14e49b9866a4f8a0c8c2f30321265e09089968bd313442f448db828e236a107c20f1371266e1be899a80430bdc0104bd580c2260a5e4c2311a8d262e63b898a859f0d2c1674ba980e24be238cc5c30e3117fe2eb85fe8cf71d7433d45f18a9e17c2401c51d1005090619a8240965f2cbc5cc4a138a46147c5094b9d9c0e2d2a1b8c37106de24520b2c75d02c92e4e2a5854f14dd2cbe1ad8b7a959f147c6ac4ac1a8fe1ae40fe4a8587fe56ba023c1e70096011c39943b187920ec24c0c8f700ea131a1a6c34d126d0c4e01f898106252a062fa84c494bf31948504a3d866659aa165cbad0596132a50fc0430729063e45c818f2815285e7c88df1049900b62f7802c93cf2da40668a5e93ab242430c49cf8a964df211ac23528cd26a606580c90ef9269e14496468e6f1cdc32190a8930318dc65149478d362a1249bc723126d24be28f851d181514de232853692171724ab54909874e132a481c563265122461f583e70b9a224247dc46b085923d6a58943091db39dc0728f048f3b13bc3ce80e8917f01ac0379392915f11ac481485d83a6273a412d27905a505660ac89a88fb31f6423e847f02de3cea3ecd02b02de120479847cf80ea01c4265477989fa142421e47038b264c1a36ec51306991996118950b011a0104a7b41eb8462279c0f58d1d03aa56c4012466391f619e433e90848bdb14842918a168b7706043e745a783a6516c87d44f389e638dc0738ea089e703940718e2488f711744ea444b84a21754125435da3c255821a6c51108660caa0b9c0251172028a0b6c331065e28ca0aec8c7145104a61e583c51cc10186030856b036a2734094413d8d2e28c2094c0610ad606d4094816d02ba08c419a9335099a077c42e412982da04f4094815d00c2128c2b5845b036a065c99a84cd029a077c08f8f6b03e63cfc1a686dd2afa0edc04481731d010d36094856b08b601840da814d1ed605740b69335099a047c0ef8351018a) (ReplayFast.packedGroup 6 0x1b5447f8b32818b0bcc1a88565029a031499a89cd099a560c08f808703b2064c15d84cf08d61b14a97822a83f3141c4f741c3966236bc5814193811205da03ec721067201f413a814b05d24fa495c9237046e08040888a0e80fb064c060807d0d6a070ca4981f913060ce42bb84d10b8652bc69681230812045c4f79607063e32022e1c549184615cc425889d173636bc58c4577832615da222cbd11b5e2e5a0c9c07d0d6a070ca4983391376064c2e18444832752bc6968193022e27bc218890d0a09170e0fc898309a2135c5dc82f71279111619c807d0d6a26ec0e19493088a52bc69694d9032652fc08b89ef086232140b49542888b01f435a81c305ee15ac49e845d05061ad4a49833913764f3c320830b08060bdc374872920fa3fd481182e50b861f9c8a288790e321a8479b8afd0d02058c4a284828387111403e81c30d6a07e44c1862309a215246118573109622745cd8daf15c1188e2228577818201f435a82f70ad6116c4e58ebd01a2034c07381111cea264415b80410b31111603e86b505ee0ce41a8830b2a9e26ec13b8c4f01a2034c2488111056e0104ade41f985ee15940a6933513de047cab182b683c714742f484631c9104ee58784df162901f62b5876d0276260c03e82f303c615ac22d909b088a3e6c82e84ad2101078e19c853f0e7e1ab418587410c8207f40fc82f30ad6078c222d09b1faa3ffc160844483c71ab4185864103fa0bcc22e808b141501f609d89830ad61db403e816b02ea078c22d842a83c715ac3b68983108e0ce43a081e308573dac84d84b12101078e215856b0eda5554b2c407d8276260c2b5876d00fa116c060909b10fe05a45a2908080fb15ac3b683390a7e1cfc35687410276260c423817f00fa034406981a7034604440f184191ffe3dac84d82c30889078e19c8721129e146446f81e280fb15ac3b683390a7e1cfc356830b0e8219040fe813b06a2276462782e3046e15dc395816f00fa04422bbc30b06721d041a88c4f02c605a49d684f2827715940a6933513de047c09d82f30537021c0bb413b8aca4cd40a689ef023e0d44062856b0eda15dc0ba813b08b6030443f413b81a6128c19c872106a2065c0bf856b0a7e1d0439f8641053609bc195823d04ae188c79f8f6b1d0242547ea80ed00ae4e04923813a8c4711742118a07183915de0a68351018a15ac3b688470fb6116c0608c231d8e15dc4038875116d15de7ff85770c464e6c2fb909b0de6422a311d4890c451f6e2b29335029a27bc08f856b0eda0ce429f87410e7e190413787db06a245d40a684ca8fb70c7c395d53302ed188e0558afe888b2c0c36a872a812b05ec2b8884b21a221341a493bd1b0231b4a9c85830c46179c36d84b7107e4c9422280950fb525160fc81fc8407148c94d407d840601f2185c5930b2a0c2a499c6d5156d243e31f93f4913f398c44f89451266243a08bc117092132260fb8228910f42047b584af20b91aa6290888723e510fe354843e987f13fc9e5458b86a205fc06880d304b6162a5efc26904ca17cc193402380463dca5cec6b90d5225ca5b6c1db09512cd65e9866117cd238ea8d88e3063e5502471c8e32a35280651b8a00960b3d9c25c9050947715ac1db963e9473183430981fc93b33e6c4ec8268946f21343d8884b113a33445828daf1665287618f82790952099a507c35102fe4ac413782b4941707e43068228940328045059439141d2856130932c940f460c26549d984ca447488d85f9064d26be03c8c9a921b08dc68e48ffa1c628d2455c1351ee121d65008a0b121a281a403ca37147628e44868a1c8cdb0cdc35a89bb0c8e1904a3f81fd05ee236c30187128b23223c44c90d10f12067461f948e85d70bac59a440589a2118c07f869307361dfca5086e30b210bae202815b100e2bac336833514b650945ab82eb169a34b435d96352c2e27642328b491c062f7a175cb57069205ec48d83350a421c6c17b8bd500c213442f484632c2e36049de95c111fe213499282750db61b7c3138133025e032441382eb1422046c9ec90af16921a3c1b884848cdb056c202880715d6296c5ea866d0a420a4c3c5466d825a04d43368b38900f056c8d38aeb080a26bc5aa479b8d760bdc98e94d90326013ca9b923d26661c4a202c40502b61e6a048c05d0122062a3cdcb530ad606d452d879b09b22f54575479b8a9e14842b8884d21aa046c19b879b05d24f4c34791f315d618fca4f8b488f37153c2908571109643445758bd5254a2ce238fc5230a3a2852202c15b191a296c38f8b5486071ec42058405031a0c0c3ee471f82b6260c2b58b530b364c6c5ab884b21a24a9459c871f036a02fe1748275067205f408d873325ca0ac4aa68099017d1c7e2b581b5293e2baa33dcb9d16ad062609a880682b72cd438f8b490a3e056c5ab88ab02b62d5c2a6871f1692147c5a98aeb00c2260c26c856d1096213444e87b1035a4ed460a8a1082b71c7c5a481ad1422056c575867b12462d520adc1ad14221c7c5a480ab0a3e2d4c5758bd50a921364644884b109a214441787b10f3653ac0c48b5501f6056c43a8b390db22db40638c8b025a353c5a68c9915392db6074807f28f62a7238fc1ad1422148c5b6871f16ae22ae57588ab17aa2ce4b148c748e3f2db417b81ad1422148c38f8b5515d62f542a48c9296db)))) (q (q (ReplayFast.packedGroup 6 0xa86575814d08ae0af4009856b097e1dac1a084f50d4e1adc2b485150ad61dac0a682a113de044c23485b6854315ac3b58351057a05340bf80130a0e0a842dbd52908ba10aa150c50b0a120d0429c82a1092a1e4495882370ca2238228ad41f06a205fc0d18149028605ac0b48505275208dc958951b0a2a182c1154569829a1adc35383510a7205fc009856b001a003c005838927522dcc958850f0ca210d422e8a2d0e2a0be44fd44f5829a004c4cb856909ea053429c80130ad6220c24b81711c320df422e9098897f053422b80130d66265c2b484bf09eb141c23489ee897f0534359899708ae14e4009856b097e220c24b81e702e20df422e81f309ea3fd426b8a248ad3265c0d1816b02c61414486849d2502386421281f3134e3fec27ac289144a135c83e4457802627fa0a6c1ad029908f66908858829b2c3c22b80130ad2236450184cd09be08f40a68b52847b2364009823d1629137eaad87b1109a137c27a8b1a847b26541a085b6829b05341aa88bb265a233c1a086cf047a314c36e82ef131916de1aa895d1f3a08f436e86ce8ad3280c4c185e9109a1ec4aad84cc88131a6c2044457961e147450184570a9a1334a17955a899b004c57744578026115c3d8884d0a3a277224fc01315f5115eaad8afa887f28d46d78a1a886f1984369440985b63082168c2f11342505c16982d11e9e0804187886103fa1ac4a62406797f62fbc268806686cb301458c433797f653fc5d1402180422e6a009c28300260baa171c3471815004e0098408859f0d145cb419f911e22648688789033d0a6e5f68bf703b62e8a0cfc19d21a21c6c0bd819f03760242092cbed026a2e8a08dcb1515fa076c5884023962e14842b940138026048c54881250236008c22b411b866e0bcc08d80072641076e26c829a824b2a443c68023086e0ab2011c01306ca1e6c0098a9105e6371c360812317d60d940ed931d062e211c011856b0eda26ac65a411b85e60cdc13a945300824fa409280248027004c2044021868a53fc09a897517cd004e1b2856b0046004c01095e3023607642668983059e06260c48afc859f0d4c39182f702360cdc0be8275059e21b4a8b843e80430bdc08d854329921ccc35a80210d4658cc5f5831704f21754210849f0cda2914171449f8ad2253a0eccb19017f037458640138276004c2db854f06ca02fc3118571109a435442590d115221e340ec40bf93062c5414d8afd093e02fa0edc2f303b65082009c5b715b6153c00986230ae2212c42690d121aa0762009c5b715b6004caf682ac8b6f04ec2db46238a42147459545c384ea36fa2dbca91161e1e3428e96191629162ea7f8b9a8aef28b438944f18cbe1142267c3330f624354a71818a899b0bdca3f8f9d0cd2199c2548ac12a5e1c4a23dcb191c0e2c3222bcb170a420ab221bc5210a462832117c9a9045d0ace159800700f904f609e8a2a8813008c52943658046469a19cc9f314a90ab657e899316190a6e1a2813515ae13c4ae04211819a0a9a0eccb0d10ae547417e8b9b174649845d041c38d1e541208bc5a7109901f613a93e9022201060c18bfe8047008c02082f7173a045c06880d302220adc03e8ecf0e2501f602082f7004601f408bcb9d12ba0bdc1a88c8b0292058c15b8beb2a36015613282110e2501060d6802300aa4da40ba87230ad652ac068811702220ce402080870b164cb2020c33901a24da41a88a152a66166450e80410d7e0ada02ac023022e01540c9c2f31521047e26b95cc80ab0ce402a807d1916050c0a48163023e4cb4334866704de283c15b827916d9047e19c835111c61afc3568972822f15ac292802280fb034406981112b79015613a814b05d24fa464595bd01a20442028c4a918e1008e0d6801b15220bcc03e80230ad6047c0b4808b02de021c028819300aa01f4011811f02d22a44045808700a2064c0419179130615ac22b86b90d76287c08b964f2102134458e4193930615ac22b87690855047e01180c1023e01f408b411f8ad62e4202ac2b71d9e1dac38b402380fa008c02a82f70ad60d9202ac02305ee01f435d8a910326260c02a84d709a22c7404586150456076408f405580462a440c9898300fa15ac02a81690106022c8bc876b1ee6419425c90b280ab008c54886bb05ee01f42b58055023e08ac38286152c7d047e1a8817f000e0ab48b982af0656312c0bb405585ee15ac08f81d92b7a1dac51d90091d0e3ebc7a18f1900aa331481d8381009211ea0c9c2f7029a014408f829a822f15ac3b540c588ba10da011ca9105e601f42b5876906a2008ca498051130650dc06294af2baa535c08b81db032623bc2678409004a020c644419384222f7a062d555147e50dc4c182f30ad61da42b8884b113a070c85890b30dde4022028d3350999008e548807d018a260ca1b8193004613642678051022e15dc204c4090ae515dea578505004a020ca284409921a0294204405180fa133c09194371306021c1c48051014a10242b944cf8a42148c52344099096227451b8a491b5e288a011c193024601f454880c513060bcc2b58769216640247a18409022e133c0b4808b24c6008a267c07d28a2141448680a509de2e2c500440988e6100c0ec83891f5e16dc81d419380fa2a44062943713061a3c2b58769147e55542b8884b109a227486a81c32166) (q (ReplayFast.packedGroup 6 0x15242b941a982aa07d40d4471997aa008a385c5f705a51bce28f943d118623aa281d51d174906269fc833f08b611749b985030312182438a46dd8a7a5572369cf0d1e0612b477c4291886234720e3c32f0506071c9a8963d05211b1e5ec86c714dd1ac61848c4882cb474418b8c03061a05946228ad50d621cfa148c291298d1b3e187962087670ecc5fc86d917491b1e5cc857f16f516de2db8a108c472f943118b848d7f0bacad18b4c8d7b53fc5cb46bb920a2fda35bcbfb147a2f42353c98f1775090617482408d471c8c2b18465120e051c0a8838387062dca350c4d7193901f6174807c83c713440f144cf8a5e133a340c74512c516a618f8c1e8767128c1d944f583022882244c17f13810a0607b8280846702c4119447b8e421cda207c33510b90ab62a48aca839f00dc0e7422fa85e53aa0b0c37d298e267c07d80a502c24a042e88568822f0df42b98af9022d0586940952908ce1b1a09dd0d102f60d24636822f0fd1033e1fc80cb0efd011e28e85490f062162011c11f002613d401182ad1616294c5778b150a3e153c0238573109a204c86a940d162e04ec58884d9019d04ee08e8733014a441c1b491d51619033e27a8047023a004c57782ad162a047c529854f00462c2c28f8573109a4354a068b170e6615ac0674047855a04ec08f80230ad6011c067d53b14a60584586404789ea15ac15680130046047c529854f161e2bbc09d8b0b10122c5c62180470ac62c549fe884d104e1a6c28f873301f6058c24484610991011e08f8a53161e153c0098aef055a04ec4048b17162a13d4023869b1622033c15543f781ba2f420b0c45b242a0582166d5b314da2de45e68bcf0a9e274211ec51f03b229845398a7714e208f49fe42ad804613d408f80131616294c577851f02f6153c2b9884b109a43541568b170e360cc4809872d161e1a3c364846115a10ab608f8a5300462c2c28f8aeb09ea13a423d41d98a92153c539418982e21cca08dc9b71be904064018a8b150502be19f85a8804702bc4c18101162e047c529854f00262bbc0ec8023109a2bac86a9013281a0b3458740af82022c5c0098aef06e62c3c4af8b1509ea04741988521023e294c0ec85410ad60624b2f82f118de2bac31b81a1015e1f7c2b48417148504060ec811f14a613d408088b1161e147457588db055a4964548410189ea076408f840f14a6046c5758101023a15b439980af03420bb45484101823e294c0ec84f5081e2c544c1931b109a209c26c8013008e2bbc587851d08c61a6c24480cf81f61ccc052801315de4c6c426882708c6136434d851d09120404084884f0f0a153c0bd89010ad62c3434080cd0422033c3ce8309264a0fdc3bb4681876e181422e94ad137d076608f81d914a5103e2078aea8bd300e40db894b197d0dce1b985e88cdb2f9426f8bf68cbf2fec5f395a3170d188e291955b2b461ec44028bda8b6f0bacaad8b4c8adb051460b427f91421ef4426827f0ae113d608f91a6893f037451443cd84e60b6c9e142cd859a2c52067c0cf0266509a1c5c2f1029e05da1c1c183093d0b36232874e8543434444e827f96ce54e212dcbc702cf041c5bc40f382560604079414d85e206841a58c6b0049047e57581ad029a0a8416683cd0ad6116c27a80d3029a0344164801307160d0415083551306326c08f81670112022c008850525c6305c13f8887063e1dbca6193c50942295c254416781a603441aa872302fe50cc99683850706096c01295ab0951047e1e6865501a6053406882c900260a842b5811f02ea068c443876f09422c2426b8ff51e6e41e483e828b02cd1286250932c823f034c0a680d1059215acade81a3110e1dbc385811f161113d6150856b11b2260c645816329560f341c58013068203041aa8723029a05fc22d954309ae2c2427a83850706141499682370952028c19586892c0d0e2e1e680c1054205342b5853b08b616dc31183850716159c2b6835511b252ac64589af0a0a0fac11b93df0146581c1ff82188c470a840a683cd0a7616dcac2862307174cb42b3872302fe278c28c846908ce12441c584a88c470f342b5845b01820a8400988d92956322c4c1814b02d6550caa584d713b513d646c84f5191516de0a682a10b6e034406982c9093a1af435584a9265a0a822dbc14d0542322c0b1849d0d7a1aac4b943cd95d60f34150814d0ad614e42b3932d0a4a12844cb856d093a126c1c38467095115b6089816313dd15a6a58915e8a2b14e424d849d08d20e244f744f5829205a4a19412182c6048408989ee879b13d457582a1265a322c0a680d301a20b241e644f585424cb40a68163079a2baa24fc5390a320ff45b943cd8cd2199c1908219061e12748da838709510a860a682a1139a260a1b2cab10ae5070e07383cc827314842a484d70e22070c2b64009801204e2150c1ad0542152450185230ae621343d8836500262c2c5598aee86cb127c4638b24854306b450182a11632148c58a836516190a86501854905422bf40a6814b182e15ac17880c515d627bc28385230a72004c2b9884d0f62169c58b8aef0d66531c07d8882818b14e4006800b02420e245b981770a1e00f404480c486cb136436a843685430a842a48523057a15cc425889d06c912fe1a38c7485430a842b5876d1462136436c90b288af3da483f84af20b5) (ReplayFast.packedGroup 6 0x34c266864d09123e1c48b8689020607f46ff8aa48207193419e823103ae106a069c047015e29841668b7916fe147c0d685490ae6561450c884b109a2e0c5bd817901561ec440984d9088e080ca1e91d516fa03ec1b483030a76118424c40af808e02bc5c285210a9e24ac02a857315de212c4268bd521a2453c3d890d516f6084406682fd033617c4b35872d026604bc31b863d0c722de49678a1919a2523c05480a70efa1dc43cf810d0d2621041cd84f0815f015405781970ad6008c42481b4815f011c2a782cd16f22dfc28f8df50046212c4268675229e2e0c0df8b7a80ab0bac023c0d3015e011cac281430292070c0a180af008e008cac2816d17aa15242b3856b120a015408184a1132e323c31b8121045e141428a41038292008c5ea814306e602bc023958502da2e2c2a480610ad62f4c4b089c9191e212c426863d0c72453c3d890d52782531c4cf872d020603f405386950736071c063933f08a1071e64594ab135e05ac72c80e11dc501560118231008e25740a48bd502860dcc0579585171615241aa856b08b62f1c5cb8573094209cc42687b121aa4f04a63896b01f607cc24e8f91038e0be45fe8054838705b45c586bf00462f542a4856b038614e464781d90ae5070e0118bd50a92070a0a4c02317aa050c1b980af008e56140b68b8b0a92159c2b58a2b120a323c2b98a270c6e213411790d50e5a1a3c4cb85051422048428a4143815e0a0c02380232b0a2e2c2b38bdb146615d4311884d0f62531c46380fb179e2d542508515132e05240a183cf8922165a19fc6e3026e2452117c233012e3c920ecc84d0c6e1ec42d3899f0a1e244a093c2f11671034e8d380af835a0b340ec80d30a7a011c0578283004604743d6833b0e6e049c0ca80ad045e15cc60d884b109a434486a814d05020624364833128f108be5aa81c3920a2d22069c2cd008e034c4c18b930386578c011833b27b202e40b1822f0ae6212c42690d121aa0cfc5f28331222a1cba19fc04706e606244698ac6845f260c5aa83731699070e14195e3059a07642b9884d21aa27a44258983120a434453c8be517b605ec358935a8313574453c40d389d2036c3ae856b05260624787404781a60cfc0e183cf045e011c2b58a310046148c0308bd50c9a15245ec8573109a1ec4a63899f01f60294521850f07fa15a4a948389082e10245df43cf845e011c1b2c2cd1306152463c8a3106ca2f3219fc047045e0a6e5188be30046556c5ea823d8f623242117c1ad01a708f40e180d3008e15ac5188a770046148c2a7833d17aa15cc5a9884b109a43443d892a5298e267c5d080fb014a08bc5d3423d808e070c069833f14ee008c36e854f0f5a02945e6851f1bea212c426914f10262f644e7867927e9034e8d380d3008e070c011884916a5034e023892f059a260c395884b179a29dc5f1955502f62f643588856808f08f414d80470386034c1e7802288131414350863b19150f3e7c386ab067a26144b98bd526362144405884d0f6213643268b4b14220c84291899f0c0a0e6407383ce864328445a38523298e267c1be80fb014a15a2069c23d0536011c0e182cd13064c6c42687b100460cf429d835502fe0a0c19082db0556563c2b682ad0462034a190c2cd13064c6c42687b1109e1e1429d84d9004634fc19e856702fe0a0c391856b055a0f4c22d832105560a0436c85190e021a3c3a1847b0842027ca55860e864308c419e853b06aa05fcac7856d01a7254406994c312da1d0c1b0955282bb05745e242ad94220cbcaeb42ab9436231c5cb429b8e32070c11e8283263621343d88023067a2cfc023817f055619347c39391286a0ab414d83d30d121b2c61889fc855b19bc99642aba63621343d88023109e1e141908a2b0812286c4fe82ed0e9e284211ec1ad008f008c11e81c3234e011c1668983067e05f4141862f2636213440982ab14da1b740528a5b07a629bc15691d505020da4a0a466d8d1e2bd420842ab859a260c98d884d1096453c0ed82ab0c5e0cfc15686c7172e147c0df42ad8dba05f4118835312a212a465a42ab9692147c0df8b4a847b008c02382cd130657b4b15884f0f0a070c8d38283055629c4536823d081203ec5338733149a0d3c33642ab808e070c8d382cd13060aac16682ad13051d3e61881a8855b57b4118835303b658ac425914f109a070c19f817d05060ab43638abd12a230c42548154855b0ab40df812d172e496455d42ab83b62ce45a6834f0d360aac07d8a9d0e6619b61768c6b1172053c0fd4047a34e070c26f8023109201845ea93d92aaa03ec0238b4c89bf1eb4011432189be231c5e342cd80c2008a14dc231065e432c0c6422f8c9a0c8452185092cb9070e011829b038601844c1837312be15245f187ad120a2f320e1c29b004601844c1837312be1524198852105062f8c518822f179a2f644e4884d10a21ec486a880b298e06340b0872f0e5a03ec0528bbf190e18dc34783992a6a0da40e1429b804615ac292806113062fdc39b962b109a209c425914f14f20a6c1668bcf17b606fe0bd8549019a084415683f1037e0c2425a87dc859b4f643d680fb10b22f9214dc06114f20a6c4c18bf70e6e58ac42687b109b20a0c519866d118e0b340b08bc117b658ac5aa884b229e033443187418cb605545634737ab66578c3d68b8a8e57))) (q (ReplayFast.packedGroup 6 0x7ec155410382121c6207ec103109500260878067023201f401185230e32366442687b1133e531c07e80fb0062212c118833d069614ec023856b03f62acc053800904aa1db43a182f10936119c389896d0bee182c1019591149d002601181fb00fa08c419e834b057a14ec2b5873f228e1aac4b682012b2229b40a5845b1ed63f5403181b900110466011806703f6043c38c854d0042289c28f8a8b1096213444e914f0f620c1c0ae410f80ce008c38c8549004207ec0ec40ad8042011c51a40678042019c51f812f015a15342b8884b109a22743d881190e32556c087412f8042019c51f80ad0a9a15c442687b10232556c86a8be5278243fc14d82f1023b011c2b5811b8ed6402208cc0ad00ce00845158021105a28ca056c067008e197c01080471482292c1b9871880cf02b403387190212076c6cc884b113a043e6d78b9a821313bc4258021008e040e44e843e80cf019c01183af00fa08c4023856b0eda032c0a5810191a6106a065c021234d02b638c80210212011c2a48571109a1ec43eb40678e32019c0108c230a9a15c4426884b229e227411781db17d2289a033c021038e1c62013c3ab099500860108027004606b438c80ad00ce137ca4f818914f103260238a6d2c3e46ec54540ad804601f442480678e3215240d6804714da29bc080851f1096213444e914f060d009e0238021035a29ea010c07d0046009c96f84df293e4f6442480fb0232043c033871929fe008c0238737015a2dc40108373066d02b61a4802300fa0a9c06381a10b2d019e0118061008e2f9c0338b86804f02b45518026815b009c28f804717a1009e38c81030292209c40994ff06921c740bd854900460184023856b004e58ec2b982a7237a1a0436f86db12762e5c42580cb0192197486882a12a7204bc25b880d015a1dac19b89050c7e2dc435482f72ad102b638c854900460cec02380ad0042047436e86b3239a029424e863706d2046a056c371080e19b40f1402782061c64703854900fa15cc42590d12a7204b40498b7b00fa008c0818349054e031c118834b0e3215242b9884b2b2207fc0bd871d1ab24344a9c84b7101a0fbc09c91bd0c4e04b4049812f05421b6c36f80c90196052486a882718fe056c05682f113d24044635890504e205cc4bb8be5004e0dc409d81e3051a121a0adc6bb179904e62a184f5024f0b5400681728207040c0bd8719008e0844066857506121e2c425812707e22f42093d14f0a92203425a883c8207011c5ee40ad80460cec36e80ad023a14f403e8231069615b416a950b071501f638c807d0386040a08fc6611695040e2b5804704fe08f4081811f03f61dac0ad816d0a9a28445aa873712be2d4c2b98a991096213431b889d0f620c846d78127027108f6509823c84ff1c7c2a68573109a1ec42db423d8a9a040c0ad8573109a1ec4156422f978e2acc5154203829649ea0fdc0470ad622ca0edc23d2ab507660238a352bc2148ca17899e838f15240238a3517ce578408384d10405070e0d68102837f06244fa8b0714cd0626530837314e105262a7827e8287053c17681fa8213011c291851d1481040e52d871900fa040c08481490806137c2f680dd06921c74175854f02f615cc6ac82a7237a212c42680cb019219748689539096e20341fc814314210526084807d0206166c06e80232b4e2da2084c10900f9050e3d8832f298e160c4a0410981ba042428e8b648213011c33d41038a9e0b3417581030e361ca429083310ade15cc425884d21aa1cb4397869d02120a84482809482130bac023890516c5040e03e810301ba2d82081c2cd13062a2c42590d12a720d2428f82a7237a35642f386db096e03240658b550a3e0d2463f94ff1516212c8689539025a21343d882eb16a62ce4156810305e21acc08e8713093a3d2c633410382f6147c2a78a8b10960a8438e932507e64344a9c812f109a209c175891b169a0dc424381e302120a14146813a80fb011c5ab407782be132202ac33b11724422023c72300aa011c0098353291a0104118856b0206159c03e852505ee2e74a45849113de058c221807680fb011c02a801304620cd41a9810302fe4e2c0d6873d028601f4185897280fb004c5ea807d109621343d8881313fa05245e68bd9174e111ca1e87fb17c505260098bd509b22aec55e80ab088e1bcc3fd8abe82870cd40e98dff12da479a081c56b020606d2099c33503a637fc56691e680fb15243958df50a46289a020c33505d2010403e827526424fa461c4103808e004c5ea854900c20cd402a872302fa527c87581030e6e15cc425884d21a2204c0c4871b026629b4537863f2cd60fc4a1e8301124a029436e8a7082674a945cb8b99019a18fc2f84103808e004c02a872302fa43ac1a9948d09c6527c5ea873d0206147c5368bcd03b62e5a081c72b10962134868914f149a4a945cb8ba1037e2e62069c491015f08cc2824047808e034c5c280af14c201540818b7b0a962724425884d15de453c41787b121aa2f540998a1915323344871948f0c6e18f431c80a50152029c07d868f008e2dec2a58b850ace24ac1a9856b028625745b881371e922df209bc54b09a2118c202839d026e12f20a1c68f16f61dbc580875914864a0432d83ef11822dda099c047015e06b45304103808e2de44918c9e81a7011c0578a6100aa) (q (ReplayFast.packedGroup 6 0x447a03ec00917e2128c5f0869b09aa00245f08bab067605f41a9823112a22f2c83e90231e0650d41c9836b24d61ea41f28bbc80e71d8c32b406780120452030c63f163d011e1db808080430024075401b801206cc5a8401396a20026033871900e6148425f8067004201cc2b580470012004c03e87290ed625ec290823100c2032c1a8801b02fe1c642a48335172e2a642b98637109621343a9889d0f62435466890e3014a1a3c12980070532523424882330a0a27bc5cc84fd0a124f4488883dd0e1e1a02010c0730a42019c00480cb00361c6401084bf143501ce03380090196006c38c80730a46025425f8ba2812b01cc29180670012004c065801b0e321524023856b10aa15cc425884d113a453c6d78c0d088901ce03380090026032c00d87190042011c2b58a33143621541a386e1159e289a033c0670a421ca4004801300fa08c4065835100361c642a483350042011c2b58a3512fe2e9435b8a990ae618dc31e8639109621343a9882f0f624354a478cd111fe029405480a704a6001ca468491046614144f78bdd0a1204dc5218be680cf02b4291800900261c642a480470ad62fec42a8bd10ae621343d8949b01f6019c35a84431591019e0048013008e0184065801b0e3215ac4a6876d18320ecc85940238e4213d4020400980ce0314064897b06661c642a480230a421c6c039800900fa323c2b98b790c6e18f4425884d113a1ec486a8daf291e33448718b7101f60294347856d250254d45bb838909ae02545528c1314c10326062800900ce2e1438c85490a4601cc2b9884b109a453c44e87190a92008c291800903f6303c5bc40738012032406980c50a42019c2a68571109a1ec41998073291e4354871800916fa11e4a228625111216f4425889d0e3236bc5b88b7d0d261484394892b16022dec1788437023a1b7c62382de81a7002406980c981922df2069c067018a148c2a685711096227438c8daf00122dc406980fd00fa008c1188009008e15ac3118a61075e052c080876c81fb008440040d38a4615342b8884d10261ec4425800916fa2de42238b7a8193134438c40c58012008450c40678012011c5c340098012019c06480d301fa040c0118061018a011c2b5876b065e148c38c84d70a9201f40848539021e15cc425884d113a0a8486a85a71b5e29ac396850715f2123c5ca814b0d1e1452084c5230e3213442a48023004204e415e82f10ae6212c426889d05424f040df814b17a63d542589110818b148c38c84d70a9201f42b5960d178215cc425884d113a0a843d88daf14f2531c5d180fb05e215b40a59529018a07e2081c0d301fa019c0648103008e15ac3b58ab30a461c642a480470ad615cc425884d113a4f0422282f12979040e5598bce81fb042408180d300121c6426b804701fa2f0c087c5390a461c642a4811681fb002438c84d101f90426033810882071c642a4810e81a703240338103008e15ac3b583310a421c642a4802101a5040e0108a3281a715cc425884d113a4354396868f171a011c21f40c980121c6426c802300c2034c064806702061c642a4852300ce0024643857322820582081c54902b5034e08d80088193002401180612aa9019e08c800901a6019c097832f0a46153403e80230e3204e429d86b32b4e032424482810205032655986bd019104e638c84d1097e2e6a097c11b0042011c011871909a210fc51588a72b4e20845458a268237008451884d90e31019e03380d30012046401182f10e32135c19e811b00fa008c178871909ae134427a852306961534010822f177214fc2b981a11096213415087b114e2531c0a580fb05a205dc04485968233002438c84d90046008414d81fb06c9019e38c800909ae1344010802302320bc4033411b8d66473498a871313e225b2033c33d1456019c5124119801213640108a3081a71c6400484d909a2034a081c49b01f650bc0c540d38a920084069802301fa569c0ec40fd808e2f9a069c04717f1019e35991cd0c864c542bb400980ce0024081871901fa3664425889d023236bc291884d0f62531c07d90d50046008403e856b0236438c347849d05560e240da88830a0e11a4069411b8e3203f46cc884b113a04646d78ba2823303f429187191b3221343d894c701f643542a48023004201f42b5810921c61a3c0878883132e141c23481b501a7034c28a410f80420762084c04717f503f638c85490042011c519852101fa15c2081c1090206019c0048ab30e323664426811905e2043c5e785230f62531c07d856d0042011c2b5876b20120a2c14381b5210242c47d7814b08ba319c062808b26990466084810300ce002455985230e32366442687b1298e03ec4cf80a521aa01f401182310ada153438e802102da0d2c08c807312be438c31b83650d1e1a74a9a8095071229dc24895790b2d0466084810300121c646cc884b113a008c03e8bf70e821052087c0470ad64f0408d41098012040c08482f10a9a00840b680470ad628cc5c58571109a4354396876b2ad1042638c80211466257c518410380ce002408182f1015a148c38c8d99109a1ec4a6380fb0ada008c010816d00fa011c2b5876b201206d49e0814b137a28ec63380c5180e02141e741038012011c5fc80470e32257c5fd400980ce043c004802100461c640818d991096213444e87b11b5e) (ReplayFast.packedGroup 6 0x52ca0b85a881eb06540ea81ad037206fc07a8067118e070a07ac1790cc2155c38e87af0f7222748a795570e8e4df40f1813b018e544c23b40af812a02b43908351003a003c27a948d03c6070c0dc80af0ace15940ca822f08ee555c37088a10f6204540df80f503aa116c05e80ab1d8903d6ad3955b03b502be04a80ad091203d40dc84f503c603dc390835102fe06ac06380af032a0b8c1a381d5103e14fcad440af812a02b424481ad01ee13d400e833d046200840bf9585060e02bc078847b04a103c619e823104020942057c351012a122407a81ab01ee03c4007872102fe4874974915e815b02b40d681be815b019c0ec809501fa06e44b381d5030a02b418084a10ace0d540908515034602ba1aac4a1132d0c1e0338306869b019c180423792460752113c2372882028c132911b223a089a1a5cc291f4508ae11593d50441015602a8ae70e52015456e869f15550b5e1a582d6866f2d644c3804d28990cc674986771d290c861c695cb0b610c7e751830b8156280a184c1d3049a3424aa68246847311fc11c4307838606fc0f181db06b6071a181c64715290c060e181bf03b6568c0ec42eb80864a72170c2e70fe50b7e30c8c250c3d0b6662c95cd07960f0482942d5a8922372168c4ad095e3dda166c30d29750ace36c8932855b2da43308b6e823f047c5ab42ab85d251b2153d3cf071e43844dd42a1977e28945dc8bbb037a2dda14dc5350ee50a6629a8764851b4d8c645807924ce4cb2142c2f50e2909fe36a893484eb09d415993d284f70b9c2e142778dea42fa030c0611655098648e8a5484ab06042868513030626040124225844a08bc16c80d3002602b43a7809481d7019c07581b4844b019c11242498a5e271211ec3e100864c32108c6fd042108e61e287f5226607fa09fc4650a6a1c842ae8b3b1036146431587a30b1224a42fc8f2a8013002409f422f801216ba112c0090491084600491ca840700248a842018012222a0ffc00909c907ee00484e683f3002427541f5801213b20f1c009173d076e0048be083b300245f941d580122f2a0e3c00917e1070e0048b80837f002451741b980122f5a0cac00917e90646298855d12a61194a26849906c6105c2ff418f8692156c49f87bd0b8a06720c4c2ed023a06a4a00862082fb560c9bb41618e261d9a08ec2ed069607d408e8155164205820b6c6590a35047608e816c82e7025cace416d82da0c3c5e48d27133905b60aa8bc903ea08c404b88852b5a4874ace836103aa49942e4822482c308c4617910882b700245aa8a7917e62f6c06e8bfb02b6049a0aec0dd17b5056e004858517e505268288f7b1ecd04ee29683f1089212cc27d41398b92499209bc5350ec6161a097c7250e4e07f2094c9550c2a2a72039c53500e5049e1a993668193173ca39401b8012032400d411d8036064413b84e282370eb42fa871482330df49af8731092d045e48189792c45043e0878a630d2e2992087c699128d0426084810e822b06cc075410f94be319480586f521750426347885318ca428c37d900c820710949ce410198c204a4afd8c3281d7006c04a40d380122b0a065c009177902ce2b184c880ab015456f86991551015634b869b1559006e00480cb035a006c059807d13061f3c069810104620cec03e898302fa0d4c7ce91fd242a45ec333826100aa112c488864f0a820d32069c07d1306032c00d87cf016608c40d681b30676150c46b88e91092132c22d8bab242a06540b7802101a6460461d89b281a70fb489b8a09049502ce00d81ad01b5006e00480d3016606cc03e89830ac6006c075816902c6051c9ec88b908be232a00dc07d1306032c081856302a213242198c1b0035040e2b181531222588c03d80ea8167002405980d381a604060d98bb48167006c069807d13060cec0be872306a6158c7ce94b501d6199c0a98163028e4f64059864f00a903f60048bb481d71324a158ad508da049a069c1b300fa260c06588d706b2132ca1580eb002608c4069926724f228140c7840c81a7150c17083ab00f601bc32b80fd140a034c36140fd8a86195c118833b223a45bc34687070e0a08a4aa940eb80fa260c06588d72856132c1ac854305c223a40d9833b074e195c07586a50e0a1cc406981fd0ce208e44248bab08b60fb4045955281d7235c26583a7296a150c3468c0302820c7c45c8aa105a9034e3528731255a07f2065c1b3015a00242d7801300fa260c46b856301a6032c4cc86492372574c25440cb82fa0cec1e980210e62032a069c07d1306158c1a98721035a08c419d84650dba25c465a40cb8d121b2c61885a880fb002403e80c98366045203ec1b300f9031606683cc80fb00245c080091626031403e8009003606b453a83310e522ed40648b9f01962f2c3d68be112ca4a92065c009173e1eec94a40c98012306c13881ad14ea05ec118833b06621c6c1788c6f03422f5c45c86dd17c21a7c2939013111e225449287e107e22f2c9ec80fb1055031603e8729015b1dbc010407d835a01f4004874880fb01f400d800917e613a45fa407d80fa00243a285ae80fb06b403e809580122c4a03ec009184e16bc03e80090036306c124827100122e7c5f88a75281e2f5a03ec00917e6006c424845b0012306c13d833b02fa0d4c118895114ea2f5c066807d0dba18bc45c84a903fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4540df80d903b20d34351823681b31d7401040d180ce1d8406882a902520a3c2f98969061a0c5c07895e701b2186a078c76101a20aa4094828f0be609b417a92b681b30bd438882af02c6132c0b7927904410346136828f0ec2036414292bb01a103663b08969062e0c3414780d905ee1c5206cc1290be6186c35c82b881a30b2c57540c388ca168c93b8147070502e61688f6d0972428a04ec533049e59cc21d40819ec6417c258906680f718cc28c40298a4e47dc245401b90c60102004d22522ba00240fe83fb1242009411d82911509002645791e128560ff40af40078982130c2164005800e013c63b927907a200a410685db0bfa030c03d8005119602041ca809d003600247cc856d004a027c06880b925920362068c04f0102176c1ca85fd018649e41e8800501a2232a06cc519034e036a004cc770bfa01ec06880b902ee044c1648491013e1f4400481b48173058c0d180b90a6206d205cc49b273202e2068c46524d5027604085db009e0e540038c770bfa030c93c83d100520014465807b1c32514403381a30012027405cd17b2351027643b926a81030014040854124960454040c0070bb6013c63b85fd018649e41e88005119601ec0408e1900ce4894004809d0a3245741fd83fd22f607f401280d9034a068c2ec825705390276003804f24f20f442ed85fd018600140408e1900ce489400488cb0a1e0274490926a813b020470c804f0bfa030c93c83d1000a232c014820d00f6009404e81a5034603449b58f98813b013c63b85fd018649e41e88005119601ec012809d01023864014820d01720a7412e80da8173232c0bb84c124d50206003804f18ee49e41be85fd01860f44014820d000a070c465898b03a602e400e809d013e04ac0408507187e2b34122864d0d0e11ac345832b0e2603c412e82251f320484994816081030f4446585fd010203cc261817681e7146429995bd036902e62fe80c307a2232c03d80250102055c06b408187a249ac4654005809e31dc2fe807b0bb6001c0028097004a020405c93a701e64ba48e1915c81e711b423780f1136902e602780050102107c218807b012e00942fe85db0172224c70c85991752019ca0580f9035e03c4237877b15a50206915801b243900262fe807b13ad0016014804f18ee17f40619279000a02041e8820d00f6262c3318009240a05dc0888099053a097c5754009800a013c01480070bb617f406192790102262c1e8866300124e5420f842f041a01ec0f38597048608fc05c85fd00f605dc2dd80f30416097c37381b4801300a400385db009e31dc2fe80c30102083403d898b02ee5144164848f092a124c0f3809b0a32090c3a1915d126e15744d98008810330f4a289384800b00a4106804f0bfa030c93c83d10f563a0c1db898b0502039478286fd02c63b540028473270a48b2002c02b03ea20d441d87a10f2a0204002922d13620432140c029041a013c2ed85fd018649e41e887ab1d060edc4c588ed0dfa0a041ca847303ea20ec3f6867d05ca26c473c428187a210c433e8e7884fb2aec5268ac906ae2af2135c0410c2e0eb444f42518d564bf2117c2df020304041f680408407010430f8100840314d403341e3919225f20edcf9b24d609920eac3990081070e72d80e71d5106ae1f582d9008106a603c92d6833f227c020413b86d60102065c5390a5e0ccc3d890d50b4e0634615850f18c501060208bbb03b62f040ea8bc3035628945db80cb172a04ec5dc95a315b62dda09dcbb701962e540ea8bc300821a9a065c1ab144a076c5e080cb03aa2f0c0208bbb197a25a45df8333036229aca8e87bd21aa04ec9308bb8827701045dd81db1782032c0d5893f144901060ed8bc1019606ac512804119a21ebc3dc90d1113604ec5ca92a5038504ee0ed8bc103aa2f0c39180cb035628941a785ab177e2d1c87f813a80832edc2a881db1782032c0ea8bc303562894052819f069e16ac0d88bbf14d6033458481e30ada01045bb869921fe521c44780fb21a2066c5a3812d0462080c0bb8201061e112c0d4866484070bb455c42019b7e2ae2020c1d517861c8c0208b4683c7076c5e081d51786032c2d584a303562894150817f1571067e5ca81e304022ddc0528bb70aa2032c0d58a2503b62f042978333036229ac584887b068a2ee40cf812321c630ac347863727122ae2100c0cb0afe070a0f1c0cb03aa2f0c2af8bbf0ec232f43ab41db819607545e18b29019607545e1875f075e2c220eac0cb176e03740e141c78aba11944a98e0f0a6d070e0d88a6a837302acac641ad868a45b20d5c1b30195065623290ec82ff0b9c468416d82fe42f40b690c882ff05fc37586f7216505fe85f86ed214905b637890b082772ddc09d8b088297434444e95392c5a04b45ba898282775234020412189fe58da07ec55d12dd03de1c8966d071d03d61a993ec81e301d496b40d382a609f493b816c815f0c3413540ad81420caa028c35300a1008e0108095015a1ca42448271015e03d42b38203044a071c0dc81ad037e03dc011814b2b1e070c4f780c7052a076c59184770aa2034c0ea80b701e1034e19784290cb6055406940f7815a03d404a87290042080c05781ad0ace1224033830727520a0429d8121093503d60578095015a1224010822f01ea21547c393a90e0e3e1c326833d0912) (q (ReplayFast.packedGroup 6 0x48e00b8023002600f444b8122807b004c01e4071952208c4009807104c90a8e00980230366005c15181ad15222a741598a9d15222af44fe8a4d155e00f4563951d112e14bc19987bd21aa1cb488b80cb066a0152159c2310836193499d42a38026008c0d98122835b114c091ca9d04fa2bdc0d640819df212bc76c401f9d7a38841058ebe802f007c00b80811196048c446955f0355048e00b801f1522020446582a3153a08c41338317061a0d4c4ab824b0566040450b81230c9a1d9c43f42b3953a2a441188017003e020446582a304ce0c34125844b12ae004c30f923f05661c0c0ab94e685672a745488231002e007c04088cb0546099c18b830d0496187c0918957247e17d41a98023229a4bbc1ac4123a6a24e3c52c812305ee0ad2151d2f50356242c9284081953a2a44118801f002e004c04082a305660c34131895704961154ae2830706b90ace5488a9d04624404a784081846259bc036951904960234186800d2851007e040801e854708c4134826705462192135ce69041a39ca01ace8d04ba39a200fc013004606cc00b8035003e2afc1358a910046242c30d85f505ce090c4c184cb05c60acc23f820d02c638e2171c0e7008208f4756426b860e2a7401a826b23fa539417182e78b0a5962171ca91153a08c455f82e305ce010423f847d1c7a3a2c095939f21f10b9e73280e71d650b8e105825d05671614734426b9d3e0d44714825d1c6102060098023002e00d400f87ef02ea44045488a9d08b208c429994f1062e0c3418e835312ae16142bd816f0496112c32684192ae259bc28c82b504d21a1c36290c10e2900d601a8a9108b2108c1274035a0024d44642933b1539007e135801706c2007c18a80e505c5007e01a836104d6005c011817526ca53bc1d185fb0bc616140b48983003e1c5404082e701c60acc1aa8f16806b00d422c42e39d3e0c5411e80e71d3500d613580230a62005c0098a91153a08c4132830d06a6092c1b1803505c50d8e2328358862b3a7c18a80e31c560834714436184d6008c54e8c51185a15742d143159c3a387c1068e22835b2af44fe8a4d158e2abc55d8333035909ae54880170046004c22c94e522020b8c091826b049e4d3447a426b95222a7411887ef0c9610649d9824b062a0b7c4c1962712aa09ac3348585003d0b8e5488a9d0ad24ad432586450a0e119423381fd1306534cb134017804606cc00982e3002e2672180ca4d155e2b24a818ac4802f0b8c00994e50046005c2c282e30026008c06d8127007901c61a9803d957a293406e8ac8802f0b8c0118013242a01d40388533002e04842c382a50abe0c0200bc2e30026008c90a8075007a06ac0d9923b002e036c118807123620e941a984cb06b3004c180d627130500f601e949885c7008c0d98013060200f463e808d110a0d6418382e286bf2f640668a7685c73c0c037835d00d63b6477c820d095e3bc44c182e3035d0d767818f0504763be21acc03d011a01bc0368425153a0c1c118826929e20d4c86083551de63bec1128f1086ab0d54777825d1df90d56106823b1de90d367438e8d047639ca180c30100260c1e55e80cd14990c0601181b3069a2a4454e83011e06010411e820b1de23be47048f0486030c041a88ef304da08dc78883071df50d46020823d04163bbc1838ef4869b008c0d98e2f15222a7471683011c52083412e8e2b1c620c1e446861f04d2255486043018462109450b8885061a546a17ac2f50dea1bb477442f59e421bec77542e785ce3ac41128eb885cf08ec12e8eac80fb01f44c140eb954a2afc34d8ac4804703ac009c1b1002606c401142b385662ad43708ae885cb3a9c0fc42e38aba22fa16fc55d22610b7602183910b263e8a16cc12105490b564f282c50ff10b465e6815716f10b263af83ae80ef003c00e846d00ed0ae61009076823317348f2408586fa1c8408c8383092e0fec04288f8855f114c8e942a9a16615e483f42a193ea02ac536429d93ea29b4537896714f10a6e0c1818100210a6602180f681d302ac06680e90f2e1e6486887b1052b30549ad4291a0b240ac106907c851f14c416e428da16242f412e904c850b41d4859820d209d07fe1db81fe83f30edc0fc4281876e0de213ac3b706e901061e3804084db0f24020425d878a010212bc4e1008109461b68040848b136c020424389a6010211fc3c3008108f61e0804084770efc0204237877a0102112c3bb008108361dc804084170f2c02042018c0a010205cc8f30a05020605c808083b745d40ed40778ac601da0bec70502f907d6295890e827f1d7c09f41eb85d209d20f3c15324b1076629d8250837f0f5c14640c98bee03220d7c5cd0479069e14c8066834b0a6c03341a38ac6534a0b2c1c100cd057e100960482af4fc4033409186660242088c52f0b4d03e60f5916081e7002c1af40d9825e1102068c0d90366036413680f915d603445ae8b2881a3036408880f912d20c64186826d051e1d8406885630e462bac0798a1702ae116408041578082285cb2a81390a8903ce0618c5325e203cc388411181b225a418d876101a2158c0ba8cdd0e2a1c4427f850f08ca0d7207cc0d9025203643b0870d0e2a03e4136828f01a2314c0b5816481f303644b4831b051e1d842b185310bc6119416a40f38e1a0be492840f188a213dc22640d981a2) (ReplayFast.packedGroup 6 0x161414441bf8c3e0bb402c82c080ab0154011815316e901560a9802304d6015205ad0b120e608ec85e40558512054c02a882505c606fc17595e480ab0aac0d88289016a2b8c0a982e905da52e4503831105c62a3416a926725c2539402a910f02da279c79142ab8512019c05a815300160aac0b89319062a0c44171967324f22a3a18ad5e5104a06fa155c289016a2b8c0a982ab02ee0bb430f800b05aa0c4601a82d7123e09b485242d7841601048214035806a3a1a16aca8d2bca4b8402a90b11d2e082c85e428982a60a2407ec0fd00450b0638586168513054c14484ca8547277c0f9428982a60a240ba88248513008c0a992790512040462f80b515c606c45ba82a3057645dc005930d054e1d9c48182d725e10a8e93c85930bf24c341c6890329ca1d9c8878f8715d50a26033815324f20b4c176942b15aa2b8c0d991810bea18749638c7b00ea270c21a888512162baa05ac15300462dd405a42039b6e36ec1058c4c816b02d401185850aba2b8c0a984cb099249e423582d305d20bb40ba86cb0bae080a134c043054d02d601081530aba49dc571815304d20ba426586590a6a157493c84c918be11ac05a914684d3054c134425384a62baa135c17504d3209426542379eca12c483a41e9a85610ea0ebcb8900b2187a0e5c1d520bd01a60eb903b00d23a1a0d9c61f00b2479203dc0ad00f5045629991a080cf06cc033811480c33c5c3778f1480b301842e6861300b249e410b833a80b3173c03081f300b217342e485cb0c26164c0e58ff9204e423c7e8803b26e21f1c33981e91f4639e496180ee83d3016403085c903963fe42e5908f0b9e07cc2e6902700764dc43e386731fa2456482a41cb8b66172c2e6805900c2173c0f981cb0f8e21f433985930c2608847d1867903d240a482b820d20f507a688d874503d23efc7e4820d1f9d07a68ac905b1fde416437782c10bde1b920e5c0df039659247f340959d2e010482640618b9a184c030809503d2117411b9279037f075c0df42379cae3f1c0208fdc83d3184c04a80610b9a164c10b8fa31fba3f1c1068fcc83af09ac11e8041204106fe743891f00d308dc832406183d2018430985c90b96025402c85cf04421734308806903ae3bb40df92f080d3117422c853300d2004c0e841d79dda09a45a941d1a42a45ec21e406183d21844063806116a606fe2e4861103ae2c52030c1e900c2031c2c9861300b2173c1108fa308ba17342e485cb012a4b840df911b25e2075c1a9826528b62c5c57786991f724134b389072837f173c2e6867920e2412cb388fb6812b184c99c40618b26184c0f480590b9e08847d18459080617342e485cb0b66018483090332ce23e9a030c061208a0834835406180c2407c7f58f8d22b20a249ae4061841a11f47ca8ff10512074202fc5ef05a9016602c805f0c22025403081bf00be087c2e785cb0b66393c74b8e870076037c23e87cd0ffa0c441bd406181ca06fc02f805926c6184c30880610082025478c4061837e017c02c9363043e173c2e585b31c4e38cc01d80df0f9a1ff4030837b08fa38ba0dfc6110b9a087c02f8059012a06d69b18ef71cd102562c2876f0eda1ea40df81b480b3016402f858500be17242e58613062a0a8c19e8094862b0164308876e80b3008402c821f0b9a39a48108613047a173402f891f00b3184c18a8237008208542e78fcb1f26037c02c87c70ce655fc8314315843e173c2e585b3062a391c738803b01be1f343fe8e6d08fa0d9218ac215043e184c1068315265e394a18ac7c70b9e037c10f8e4a8623184c42f405f8b9e087c2e6831503e608542e485cb0c2616cc1ae831100be39e473a81ed08fa1f343fe836586f60186030802280bf0d7419d80411f9e41e40f687c70ce6262483d92f51e06017c2f7907e86bb0cec8138e611f7e07b43e38673131240a497a80e51de10cee19d90231cc208f480c433b8676010411b9050867739ac1068e74854726ec22f41d78546075a188ce7d008241f2030c403042a087c2e785c90c2611640f980611216037c3e3867306ba0c4497881d706760a8c44281b124290d762c9917703662212188c3111cd645647284311846e0d744c48fc880c3100c22c85cd0b92172c2c9836d00c22a4c1b2830d0622446c1338aea80c3102c201845902760dc41b580c1080601844c3807c86e30aec8bb953b11950db673c836d05760394783436da0aa08dc73c436b9c4208dc75b43658ebe4b821b1d4a323fd069636081a486c3315c3e883078b260c1c00a917686bb08dc82b43598b0a04021aaca9717a10d4636a93b511461bfa1a6c3a10eb50c7618e9033041640f218ec26d00824272056c0ad0a310c560f9952700763982183c595070e1002180d081205e010474042e791ce0822171c1ab0b0a0d34171823d047e4292099c231066a4e2c09942e39ce641a41059064856b1cc434842b38402422a151c30d24f906b60728e7e81030204781407188ae2c1425884ad1ec100f6009807101b60acc03880230366004c00b803d15220d4c11882a3133a47f40d68097196a225c0088075112106b600982b480e3008c0d98013002e06b403842b5a42a0a8a159c013004606cc0d6801682472afc5628697158d01c654e8071004606cc54e8a91002e004c446812305660c1c18042b384620d4c9ee94f11121))) (q (ReplayFast.packedGroup 6 0x29dc53c825704021a5c83b817d20f905de00980cf00ce29ec051c39b053900a6090846b08ca143c0698009002618dc0338029074e2b3418192190146468c1ea810907c227dc4738a8881470484069846b06061d9c2328acd2432130400480130c6e019c1c1817701f606ec084955923722baa014c46d08d6048406780d300264dec1f381ab08620e04014815111ee028c3268acd0b2e1d9c10dc1a301b5028e090850f014607ae1cd8a7a81471d9c1da92310c5a549462e80a280534dec1f3836900261194538846b08c2034c004863700ce05dc48480fb060600a40ddc9f7106e2a22014c1bb13f21a5c01441bba7ce29e20c9c9ad12620c441b240cf8026034c3a28067070629bc0c98767019e0a720c9c0130cc2034c53b8387001218dc03383830e420c441b287310e7248bc33f886f10e222743d88813277206e40f58a6d01862ec2067c2ef06c902a62978333069205ec38d8383294a20dc615801911e2029c054888f166a43443c981bb01fe31b44798627019d034e06980d10012004c31b806704b6064c1c38a7b14de2934a528c2b0cc20b9c071888f1132453c3c480f117620e5c1ce419380ce18dc00980d101a6096c1c1813700120a9c5ee8a35124630ac5648b570326223c10d90d108ca2a5c05c8a9f15350a9e24f94a51856038c1cf425b940652940718b1914a6433c586421b946a0b9c32f419397a229b4513818f106e0b9c12d40d381a20e0c09b801317f6057453c403f88ca0fa2004c00905de05ac0ba80130c6e0e0c05080d30e421904323819313aa00fc0ca8a39099611ac1d4851922f61084465419382e20e0c00482ef06ca034c39883990e7219340b581750026040421881931c32085415394e52a86183c00f82fb01c238ec0f98e7d0dda0c9210ac1ab02021c841c1890907020ea418185ad11f5064e00480d30c9a064a069c0d302d60eb2069c16b01420e0c00482ef06ca1d9c200817102ea004c06982f3042a04040d5821b0ba6181c9c786c507f908562e489d481a705ac050838300120bbc1b28767080205d400980d3063e08542e4838305de0d943b38401099617d4566805180a22baa200c3832ba50c7e08084310ba606ac1c182ef06ca1d9c303821b279e46e406a82932a860bee782820b1c59086e0d581010ba6181c17783830e461074490843112120ea41c081fd004a18b405191b901b5034e0ba838305f60154b1180d312064c0c303837f0201002600480a185e20be401e400982e205d4009800901420e0c18883650e721cc41cc85d3072a16d4a7288ca814305d40b5800907060c441b2873902e21cc41cc82a30e4218dc033810112121724976821b007e0c7c28c862b0842100432980a104950c7e1c1831106ca1cc4235896d01820c84585830b063e2d3c0f989df1d490c8676180e71cf90a8e1888321020206563018204815f0dec0ca400982d605d4151810100120eb432a83350ba6193c31694f8801305d415181010ba6193c31692650caa05c4009906d07320e54a728009015e53e2004c175054604040b8906d07324e540d580091f32216a151c70302d605c40ba80130b924bb432782f3043608542d2906d01fa1d9c0288b5301b63a0c14982a30dda3c2a202c70325da022c10243fdab9254921fcc0c101321eda1f6c3832351008e8119051044a41da010c0210045045608a802287d7452401142a98552008a14cc29900450a961528022855f0abc011428f851e008a1f4d2b500450b7e16f802285930b24011414b8296008a04ec09d00450f868a6802287bb4aa401143d3a78e008a0e3c1c700450f3e49c80228243048401140f781ee008a19bc33700450f369e4802287972d74011413f827e008a094c129004504de09b802287932554011418f831e008a0c8c191004501ce0398022824f049c01143c7a826008a0e0c1c100450f1648f80228787225c01143c19676008a1dfc92900450ef657b8022877724fc01143b99526008a1dbcad900450eb65ba80228757266c01143a592a6008a1d1c5ab00450e762f180228737109c0114399a89a008a1c5d67300450e269f08022870f459c01143838aba008a1bdc53100450de62af802286eb1d7c01143738ac2008a1b8c45300450db63b1802286d71d8401143658b0e008a1aec58500450d662c0802286a315f4011433f8af6008a18ac57900450c4629a802285df14cc01142ed979a095c5e342e397b2095c5e942d98046161418840f581ea008a16ac35303ad0a8e7b48f3d0546425a160c59326190aae2c58be683d70d1c52d81eb14cd067e1f4819e85130b8c0114253938e008a11acf55095e3fca102c61f00b2185a0d8c70325d9047e0059298813f09141a840778aa20e6c25e833f0975011603a917a8043027c04b9152801301540a98021004606c42ae804500961d9cb11897d074e0ea433882ef0992565c30a808b0a22144c1ac82eb186e175c06d800880970bc43b340458046008402a81530b562b6cb118903074e19bc02282ed02ea081462f92f10b0a08bc9a882351521011648180552c460e9c3378631257a008c1a780770aba054c16986cf175a565c03391ab008a012c1294021804206c40a9828905b2036c08f91a30a2d0a2602a8153023e0f5c265411f9f3e46bc3388b53023e42b485c86f1218d09ae0c1818100490156144845d00aa) (q (ReplayFast.packedGroup 6 0x18601f80611e6e2f1c0b38a2680c300fc176405181a20e0c09b816f0116021c07b803f0026013c0288c1114fe0374604405182ea022c043816f01ee00fc027800702d2019c5e38a272b462de458581d3059652e4111404f8116100c0328087000e019c027821d043e085c0f981b700a2094409d80611b0a093c06f95ad2b3a05cc04c83f90f8e1f2c047824d04ca04ac8be833d01463b947978169038a3d4a051c0a31e6e0a1c59b40a3894607ec37486f50df601ee32c909680c3022c0338007010e100c032804f043a087c028813b161d01462018fe700a23abc127830a80a307cc0db95ad2b3a05cc1fc808f1de204ac7988037039205a43e381c51ead013e0458083009e100c032805124ce009a028c08b08060194027808320ee4094106926720a5013e0038662805308348294027804608ec12e90188033003c00ac5f50409003e00780150b261734a97817507ce081200ac007002a0e0c26281210ece13fc265815102d205ac0079623266a001400c815f0e6a256c123840f1292009411780b10b6900661c184c502421d9c0af873508d6144c28892ef09462a4457580190c1a28e41938635162a009c110932b0f563a0c37a81ad1e19009e064829f0656098c3d58e830dea06b476b8ee11c6a2a1c780401984564e3c19d4015801e4cd4002800707060e6c26584c502d605a40a8846b0d8a0adc00a82050c3e068c0e98aea802b03241c184c508d60f9c9ca918d187e02c4800860d00a1003e0b184ca80130dec1478203001a2782002c38303d6002423283e9001e0e140029361073900161cc846507d2175c007817d074e04bc1ea838500120dec1d28383000e019c1d6816b11ee060c8d483ff013608640fe86af0d1200149808662800b0e0c86d807b06820014127400f88ca0fa41cc80090706016c0bb8299051e05f4101800d001607c48d4400987060024a95805b018500261c181ea800f0e0c06980190146001c232951f28620e6402d8177085a05bc10140078032003c326802901a60024003812d02a600545934007804e001c00c800f0c8e19041c180d3009d002601380070032003c32386410706034c004804f93aa574c51c40098052033401380070032003c32680a301a600240098151009e018458a404f8c82193439082ef070645eca7282550a3211ac51c8a90804f001c00c800f0c9a028c01480d30012004c02a819526ea04b40b48b15002a0334030833b29ca4f3a00ac39b17ba54e43e188a71bba1b5c5cc4007800e05a42658015070600641778365001e1ce400382690c9a004c0378fa303260f8490a834b15d5001e00a800f0e42006400481ab0202080c9e7800705d50056007872100320054a9881ab0202085418183a9070216b400340158032003c326808b1521003e00a8019001e192c00485c90ba604040b781690b263e8cacb8a90802b003c05185d5001217242e9810102de0adc06983e516020a42007c01907060bbc1b280d30ece052c0138751002a02dc00792ef09960f840b48381023206aa007c01329ca006405b800b001e003432280a301a617e430391770cde146c0088381061e03e4117401580320e0c39180a3002a181c2358141015d005600c838305de1c8c00992ef098a132c490846b002a23da013c01907060bbc1b280d30ece052c39180a3002603d4a9280db062e08cc28d8acd03262484027859711ee009a0c9c0190706143c20e92ef19ba17d4080404f8296006405b838305de0d9406987672a4a0c6418683e1009e092a030c2f500c23b9a0a5d12300320e0c177836501a61d9c07a8aea82730d4c5754015802a2b3410d8596815f02b4069838311ee009426383a9037605dc9e78100815b0bbc0c1910481470e0c00c82ef06ca034c00485d10e621d9c39180a32432196492d86c5266a0cd4235840102c6054415881df0b2e00942d68c5d0159028e1c1801905de0d9406987310ece1c8c061401981a60e0c00c819301460e9200cc02901a6002403382290032289c5e280af07360fda057c5590c6e1c0c09c8bcf25da081406e8c2b01162f442c88903059d0066033863701a600a412d8009038628a4055814b018202bc00c8bda82973b0c75e86fb1d5102be1c1839b17ba019c51480ab0c6e034c014825b015e2dec46387af0f6a4344701814b102a54e42358bd3082204b44b689090275070e31b802904f2019c069822904b600240098357146a28441cd83530caa04e42029161133a070c19086fb169d09e60dc8811103243443dc829484b72f345188bd906ae2fe41cd801917ed08a601480d30012019c1148ff700fe03a65e68a3101d22f62114c38301a608a40c98029001204040d585d3072a0e5c175812d02122f342f28bd884530e0c1d280a3073207ae0b19276800b4d44002822881471cc432a8313014502be324838306220d9439880d300121374a458395015e08bc0b489d51fed02be32484dd00120e0c18883650e62522c1ca86430e72034c3d281d304f20adc0fe816f02c62a9c15140a3870602ba014c0cf002629ec014801300ce028a014c0cf0012004c31b8029070e29ec1cd8a79152e529441b8a4d14e2294c052810704122982014c3830052034c02d81770376080c216810083770e0c66e417d854a05a40d5417787062a041024029819e034c009812108ca05dc01481eb14e2) (ReplayFast.packedGroup 6 0x3ca403f8e45024e3de47b98f6b02560f7c7af821102ea3d5208cc07f02de391203fc1271ef23dac03f8119024104ae7b981271ef2097411d820b1ebe3d9416e8e44824f3dac22c8f6b07ae04867b28f7d0996045c4c1411fa30258c400583a52bc904667228f7304163df47b983d71ef21bc41ec83d11ebe17842dc94e910ce45f408c8f511f36128c0fc41199c8a3dcc37883b0822f12e42568f72821b0e0c1e74109a3c2175c28c91a912850146011835d00a101861bc932880a3018402841038042434a07ec3e7067503e60098a6c811312c404440f786ea0322075c2e92bb103a653b8bf901ba2f62069c23720c903260d983be8187195419c82611d81030603c81aa81770e0c06140b3855a077436c9694815f58c403440a3a6ea01a204dc63704f1024629783330e3615540bd86d506920924861962d21e6228445387b10b061f0c048819c80a30144832409980a24194051902080a30264028408f803e183caa182fb09620384720408d85de10ea028c0512075017e0138169000601c44c1404d82020dc416c81008067568c538400d801a00cc1ae906f047a42aa019c35d1d25003600680331cf2010483c403386ba0034749804121550036006804d0136023c02f808d24f23f7c177909d2106105c07780331ef6260c2588f74806717bc01984a3070614642608f75058a27943ea9245108623f43688f4524e642d2046c05f001a013404d80332c6246049ba800b2bca50ac16f405f809a40f42fa93751eba58c425192791f8a081437480ef00be1a0c822870520910036026809b0066003422c9026801b2d6c1c1808d01ee0034005917703e2164c1c691a9066d026e6f98d870b9a27b2047c04d1cce3a242e685f5011e23941c8408f8b9a316c01996312302002c98682df082e39e2026c033009a399c62d8e851cf2023c74792731c7e02bc177841724f203bc72a809b09460e0c28c84c110d6390a057c5d70c520e44006800b16b607c41f6408f81de3a1473c8c5b00661a0c04782ef082e49e472a809b09460e0c28c84c10112390a04dc9831ef612c4721408f9d0a1bdc62d80331f2239345a08473039e38fc5ad838301190226375804e809b0134044408d86c24552026c20b20f201345ad863b084a3c4c0708ec8809b082c83c8ddf00660e0c026837b08ca146420b8307186901365a092791fae040c76483830946377c01982ef082e146426080ef1ede0b144f287d5248a23f40708f411e26013416082ba8113180418e406f8be64af4008916e80cb0194840406d830211a4974400980b60a2410192e900110196740823d20b9018e21d83fb0cd5017616f863a809f1a0c02f403f8e4246a439d4035806a0b5c852826d207500de1df8127260100a613f8bb2804f000c93140098012047c8c04009804e2d6c02d846507060dec1018519060e0e4462b800b0011009e8a1838d00ca0e3c2c988e50355008e0138022802f0cec000833b130605a4038401186f20f2416a400382d2013c00084cb008601bc1ea808c800305a4000804f02ea0b4c01e400182de013c0b4817500ce004c03f806d296e01540ac80890536004400180012c460f6c01f8383002e0344ae981e3026e1c4c88d86cc802f3d3c892825904be17ec07e8007007e005c1cd8adb01661964348810901a5005e88e866b2236089c3b387270726026c19e83b8800301b40278003224a096412f85fb1e9e05bc0b494b702b20154008829b0112000401f817500ce0d744bc83e3022e0dc438a82a5223a45bc88d82270a2222d41c983f901d642c2001c169009e52dc02a800126f60f6c1ec800724690006027800100aa005a000d37b009e05a40ba816f09460f6c04483d9000e000400180291e5d000e000817526f60f647f34001a6f60f64003829b07b6013c0b4816f0946000c79880011eb603b401b8fc3057e018c17286f5208100de251816f02d24dec1ed83d9000e000c798804f053600047ad80ed074e52dc15e81590022023c0578ef514ba01743d382e50df640fc1078f8b036e00dc3ba40af87b20f6c7a7866280030e9c25186fd03f220d441987a10f9219cc2c691df0cfa3e347ae80ed25aa3f14a5b820f057a411497f828b090200040864003a6f60f64003829b01120f6c1d3816f009e05a42518029015e1bf42dc81f9106a20e48a287c910d24ec4064800305021f640f9820f1e59000e25186fd03f220e443493b10002000c7938f2d05ca0af4a5b409b8176030404d83dc819316e401d91e8815f128c0b4804f07b602241ec8007005205bc79c402988fe08e401c81ff106a45143d082810b66171c2df8f751f624c4414181e4804f009c014902480c3018404c80a384ba41a2027c1690996020c043808b01f203a4064804f06ba05bc01f81750026468c38a8119075e2c5405180ae823345dc2ce859323461c54ac181190ca2165c06d90fd16020a3208cc2ef03a2165c6288aea81f305a4265808b0106021c0b49177075a0b02074c007009e1a440dd40df8516163a069c0e914ed032623681ba815f3fb41e286fd2085028e641825d04ee403a04cc225041a4292030d021078a014611d9042809f013c0458458809f05bc045808701ee00fc02a808302d205d4033801300a2013c03093350032009404782ed20463fd479b8f6701da0ae453e8baf090604c4b3785e903e5)))) (q (q (ReplayFast.packedGroup 6 0x2944fe912d143100d601a83bd142100d63c388a5146a4f6c00989f480370e1c1d18a1b0e5203442b78555254a1f043c38a2907e203342278a110cb60f1a006c03506f20dcc006801b070601f44c185470a1213f42838a7714f629bc36a871d0cc20aa43a38a4d048a135445088a5114e022c5388787022201dc53c8a6d06e20abc1be803b15e101de0bc852d07e2009c25287f0807719341d5403586e600341c1807d13e9006e006838300fa0dcc4fa800d070601f44c1837306f2151c28585090a0e29ec5378661006a29e414e8a530076228440e961f0e9a0bc41a18a5b18d609040d08a612b4629c45b9801b149900ee0068373006a29e4529852f06660e0c03e829d09fa141c3d890d5022206340c58c2b1762029407d863705ee4f443bc924f06e24e3a00dcbc90162031c157801a806b00341b9815714c20cbc1b6837914f629bc330871d118a05e41c189830a8e00d43d787b50f66227443987e11052587c3a6911105e20c1436f86db2b261c4438a8a710d1e18042318529020e249414b848b0cfe0fd401d85c70f0207b201ac15706da00341c1807d06e62ec40f78a52801b00d400680dd169500d6006837916ad00361bc80df163201dc1bc80df17ba0e0c03e8a35068a2e94286850b21d62e1c0508bf906a20cfc04d8bfb12ce568c01a800102d2003204dc38300fa0de451a8bdd09fa0f2c45e809b17a102861a8833f0706260c840909b08561bd40b58ffe80ef0dcc1c1837901be260c28580e500ee03a458c80a104820ecc1a8833f213502861bc838300fa2f7458c935b0f7a43543d88983170e1f5c19789d321fe2f445fd80b5075e07540628245062a04b40a4407786f2037c072850b014201dc5d28241163102861c1807d06f22f749ad87bd0f62260c27e8507170e1f5c19789d302222f445fd80b506da0754050833f20b901de1c18983026a0af41bc8bdd26b61efc41887bd21aa1ec44bf85471a5a055c1558bfb08c6133c9598cd11856438c90f810501fe029c31c863d0d0601da072c38300fa0de451a80df870603744c194ff17322c34069c213157903161a88000816b0dc40c340af87ae0052050c3830133028408d406580ca02641cd80ae81332aec22c80b50132260a05acbc500ce0194513801314da03341ae83f7027e03447cf8bc7179a2e5c1ad8b791616069c1f5816505e61ab43218c5d14723c6a04cc099015f2f145e8801301ba29b204ccbc5015e02d404c8b96816b01940098a6d00ce289c05a8bc728d221ec16840b580ca004c53692a50f7e1f8c1ba81a516f222045e682f92b0d02be032801314da03340948bcd01322e5c0cc80c5178e06945bc409987120192044d2a50f821e1c078865b077d019603280af15750196032898300ce289c5e78b0b01122f345cb801314da15fc9528b790f7a233455d4065813201945e88bcf00ce289c4c783bb172e1ef45e280132a3a29b2057cb0b023a2d22051d07706ba429204cc01314da019c5138bcf16162f1cad18b79066a02245e691ff111e43449f380fb013221b45cb951d178902660338a27179e14bc1998089179a2f1c8ff88990f12063405295a316f24f9c07d8b0b12622aec17989a4811303e40328bd101a2260c1d18b9706d604d403f816b00ce289c5e7852f066601945e883a3172e03444c192a50f7a4354396868f06d61c42032c01313d629b202ec3bd15d5013e0b7849c80832afc54b8aba806b2fec1aa8be680630d740b48000805b0b640518000804f0fc4224400b97b21b645cc4001801600b400080270131000600591a3005a002c0008983005a0a1408b80d2805b002c01680031306498c443402d80160d640018983067e05d40b7805b00fe116420b842524c600b41c5966f08e600d46f590651e8640247668fdd021203b4018837721621f4c14585de806b016c03f8245095e08d46d98f351f9a042406f9072805b002c001845924c6105c1ac8983067e05d40b7804300b601fc02081af252211cc01a84af005a36cc0849072806b016c6f58035021242c2020c05b008237ac83290a51f5e3d0c804810903aa0a1c05a8717056e1be45c7404180b612bc6d98f971e6a04244ef80b4806b3ebc4d18f42805b01fc1218245095e08d47e687e51f2d002e005800d80ca0c0408f90812116082c740400b80b601fc0208035001637ac74390a5047e41948598459082e108c2129279001a3b347ee89e50fa61f248c480e11f5e3c6402e838a8017010401a807f011212c44c18383099649dc1c58a8d001a013c870800b24f2499c01683311d1900b61058fb31fc21704016404f811212c40b6804e81133a6410590be809f49e4044820b1fc2013c85e40899d1a3a5c0448e56808301041cb8069270e5964020839700fe12bc04ac4cb1305010602084cb01a6260a020c0410016460a020c04120ca3a1c9b18b2c8083039408c804100d2005403f80950e12476474c8e5d05861ba4b2d89e4812b01040578069002a128c374807f012a11f40fd88330ce649e472b89e51d3103969c380e502433aec73940e5a532579420b805b26c658c416f8c6901ca333208cc1b500d101fe6898d111ed601fc1b881191ef204847b29183234658c40058e45070650ac8988f73008257947af4121872e048208ccf731ed601fc1b8825d0476082c7af8f651c8a000c2f5407f8232) (q (ReplayFast.packedGroup 6 0x1ec44cf949b16f603ec64b8abc8017006c035800b002e0dd4326833d17ba02145e98b4b157a479c10981d3165d005e00d805b00160dc40358b430ece2f6c199852f01be2f4c93095a311322dec3c4818d014a005c5cc887b1306001c12781d31579005e0bf82e90482017a005c05b003601ac5a1835d002e1d9c01480430c3e06cc00a806f006e016403080fd01f202ec4c18245001641fa021c05b0ece0d74144804313060014171806d8572006a021c01b094609141d08f7b01ea01844558b3c805301ac001816924c6260c1ae8070802f016c5a1819706ea005c001898300363e1c3478bdd0692080404f40178c9a0dd41ae82ef001230fc00b800d0511005e00d805b06ba187c0d981771306091483f8029037e05548c295428013016c1ae80090086005a004c01b00b602dc7c3864d06ea0d7420f8b6b00da123405d8051012e00244c1831b0c3e06cc1228de101e6379c0a180b280d701ac018c05b00d200c2025c01b00b6012c06482b280d72f741d78bdb00360d242ad80911306063c05e8003025a05aca59859123fe2cd202dc6e90037004c00d40278cc21c741f88551113a453c40691110966009a025c35d06e200c2022d28703c20362018c2ef006603240184043802a0402011c0710129007e00f80230512010c012401f80d60302006c10104060034025805b07f6011400f954305f6038457688d480e70e0403988f680f30d740c192af29a900360068b5e80e70034056406d801a01b2004c00d001101be00681d680d300341e74063801a2a7a02fc00d040d0176006892080b700349744051801a46a2025c00d085900f600684c8806700341b2401b80ce006c01980e9077a2d4a019c01b006600f405f805d163100f6006813706da0f2c03984590c1246bc620803c8067006c53b89f502ae0db452983cb079a02d40328bb10c6e1ed440a81b914dd006e00d804b14ee29e44918a6d05de00cc53d836b01a20edc1d183c301e201e40b48069084a0142019c92314da294c3a280331306016c02f80a5016e02c466887af113a587c0a68a5a80bf29bc4918a6d14a6018c0378a612b4629c406f805e80df05d40b78a4d137244b404180870fed018e33089830e8a248c5368a5300c6037c53895a314c20bdc1048a4c80c707540318f7b0c7658c404740638356415c03785f300c5016e4c1835d06e229bc07881d5013205a47398069084a3aea019c92314da294c0018a6f00660d741b880f100b601540b180bb14ce29c4aab95a3114229843d890d519a230ac87180a50c6e1a3c9c48a4c806700344918a6d14de19842ab800700663344052808d187e0fbc2628397008a1124aa1881d0196133c5384033800e248c5368a6f0f5e1ee444e889b2aae438c52d8a670d1e232402a93e500662982025c04b17ee056c0ae8bdb17f603341b580d107463c3c092917f00fd012e00d804b0e8a03740748b4b161a02a44c194ff018b034c5cc40a98ab60d243a28003031e02a45e986372b462dec17b859121c62af43478ce48097006c4918065009603145ec8b1501d21c8c05d8be32b462e0c56d8ba12a3a1ef43d890d5291e334461590e301f6029431b868f27122b12062c0d117ba2c64062865f01be0eec02a87bd017103160688ac902fe02e43de87b121aa523c63990e28097260c2aa801b124601941778089009603ac096917f01ee0edc5ee80b9019a1ef40628f0281ef0d7c0cd87bd01ee3c0a075c00d05de0d94075836b17424a9409a87bd1ece03de06584cf17c503ae5ee8ba5017204d43de8f67018b032c2678be68097006c49180650112260c0628071001a248c03282ef01120d947cd804b06d60d3c1a680df17c6568c0758b82809700347cd892300ca0bbc044836500960b4a062c00d0036248c03282ef01120d944c1816b02d2058c0a7814501ee45740d48f7b0b3e164c2fa80c501be01842388161004a0c8c05640f7801a058c0b4812d0aaa006c4918065035603f42e680f706be2c54074819b069e1ef4a8390d501960b8458090e281ef248c032855507462f7458c80cd0da6066c06d87bd06521ec406587d68113260c1ae837101e23dec0b4828900d2109404480c907460142044cbdd03aa0482028d17f09e5006e51889f50036289c24f8a3506d603441d183c31306286c51480cd03aa022200dca33003628d41ab8a28807729bc53c8a7b14da19842ab83f10076249a026c3751f3d00fe25480f4806301e40184011801a0bbc1e0839b06ea00442118417007d0046008813f00a1004602680f700222baa07bc00d020e067a026c0d101ee0132028c00d24c6014409c810503ad041e09c834c806f167c01b836b040904161e48aea80f303c403c9267077d03e6006831b271e57d4166842d0846001c4a1403180620a2204bc0250b2e025c08a40f3846207dc1334085801a0bbc1b8837d0d22021408983e881e300341e7800081cb003410081d7048a0d340e540bd821a0002024c00d00924ba405e4077902e01da04dd52b0135018e177806281c70bbc0f440df86e22a5a014c4a30051029e1a98132813b027405340c786ea0622062c37101e502d618888bc814f0bbc21e40a1862208b204dc1c7032101f619a83088077038c2d04035945220743c3881321aa2294508803b146a4ee401a82fd252a28ca01dc3531406070451981f52b4a) (ReplayFast.packedGroup 6 0x8602d8001036229444548a4e801b016c000801b000613540098a71002a0dec019800b1cfe37345a1800d232a0404844816b02e20da437b8f691e7a425c25384ab00a20fbc00080ed0056015c6e58dcf00ce0054023878f0f42042c03282a10a5a2b9200fc0010036000c26a801314e20dec019800b00b6006c000801509aa29c40338767000e007c0d6800f29ca3c3200fc01b0002006636a8a7a801f39fc0d680e71e1a4874762400b803600540b4817500460f6c8ca4007805a05bc00c40038026002c4c1800f00b600046e68015002e0e6c00f81a301ea0d4c3338067000a001ca5a80030042035c90a8045022a030a001c05b0002019c002800314e21404012c01b000229e41b189f48043000400d805b021e01ea00fc0db05263c3200bc00114f5003e005898300b6006c00086f514f60e6c033800514f227d4538800323fe568c526889914c21e241798cd101ce396a005c983001e004c0008a6714b6054c92c800a801f005400783a90026006c02d80010dae0d1c0338005019e005ca6e88a10f62296c5268bb105e64cd4529807d2259005e0008a6e801f016c00d80010046005c00f86d7002605ac8ca8ffd001e0b6c530401f802600040a98a68802f000401180170026054c53340178036155c1a386d70e9622843d8801300b6006c000839d0046019c0b59195001e2ec200ac01300b6006c00080170366005400f839d1306091483f90510daa1b640ea8a8300c229a200fc05b002e0054011816900b6000400d8a7104ae005c00a80fd2bca57d4a729542802f006c0108017003d008600d8001002629c412b806c803f00a44c1401d8002294a00cc37100d20df4a9482b5093900361b888ac801700040098a4c801303ec64b400180b600d40c2800b032e012c0008b4301ba019417780250ece0074010898300aa000c05c87bd0f622c64326835d000a00243eb80e3022a30fc99a8019001a007a010c01b00b6002c12281d5006e00541ae9050803b006c02d8001004a1d9c0258065001603740668371003a00840218ef1197600e44c184d517ce021401692d3009d00e602d8035001603342ac817b0006001c00280fd07ba2f9c1cb83ef0a5211d4407401d80b6012c0328371000200943b38035001603745a1818506fa0e045f38b190c9a00e44c194b504d6025c00e814708da01240714039803600d400580cd032e06f426a887b170e3c0c5d2824101b5009602d801b009601940008b43001600d41ba803906e201744c1802506d20df402f806309aa2f94587806b21c6223c868951d169a2e6c063804080d7006c02d84d5001603343768af30dee1bec035808124a63c12035c19701b631741208b9b058e04d41388d0321d1018e00580cd032e3c0c7b380db026a01ac83e801b00b62bcc091806304f62e6a035c05b2b0649ac011406380b6006c57981230d2e09ec5d1405f8036012c0328371001600d40668559025a058c0b5819b0f7a1efc3d8882721aa20c402f852909aa118c24293f30dde3fd202fc01b006a2f9455f8cd121c630ac58780a50d1e2bcc31b9388804b0dc400580cd0042010c02f8169180100861b8819723fa53940108103004a01d407e405f86e2002c0668ed909623c3202ec05b0096019401c837100020dd45a1800b019a000c003805d07ba03f41f7839718aa04b4a15405d86e2001c00580cd032e0dfc02e84011212018c0fe8f03122e036a02ec2ef06e20dfc1c0805f083e01740398ba902a211ac2cb803f15d5018e00d805b06fe065c1b88005000e002c0668401121256ec0fe891701b63c2c57986fb02460bcc772405f800e045461f88f7007900e602d801b00020dd40258065006a002c1ae8039048a095c4c18055000e00145f28b9b066614bca8e8b0f0f7a1ec40c680a506ce10e2000c04b00020192025c035001609e433c8035001603342ac892d26fa0bf441187c526b5000600580dd032e0bbc034804b01e200cc5ab816302d200042118417084a01e458c809d2676026c04440358016019c02f80671422019c0388063006a0192031c01b00b601ac1a9806f0402002c033803106ea28cc50180f500fe1a8c0318a2b027a095c28990a113fa029c32c407f80b6006c072898280e30d4c32d87550cf2016c035806f06ba006c100806d21060914003898280d7019c035807f00ca01c401a865b01e901fe033808300fe280a041c06713f901fe00d8071046201fc4c1806700d600c41a9808b018e286c0ed887b04a628aa03fc01b00ce01ac1b8839b146601c4391800b0176001c51589fd0a4e079c50d951d0f7a435442292611432280c196934a80e3019c508406b80ce002c02fc0dd1469010e1ae8f028073016c00580cd1e0601b462e806e806b002c0668559006a4df201bc01b0402028a005c00b00ce28a2016c06906e20df40428c2503b20c0a005c00b161900061ae8000805309140364001800205a4016401780b60012005c01b00160194055852d12b2005c4918bdb0e4202d419e83d30c6e190c3478b4b077a2f7401487b110263254463949b0826104417f8b7b09f20fcc01c8685108e09bc1208bd30bba2e6407f836f2a0626a4420402980362f740cb88a10f7a3774a9c86d7025a09f492c8b98802f002c032892317b60dd45ee8b4b018a006c005806512462f6c1ba8bdd015614b436b8ddd1142))) (q (ReplayFast.packedGroup 4 0x9045388461039a2ec2002c00114f6006c00080070dae1b544c1805514cd000e02d801b0002001c00b86d70012260c0028a71070e299c0a9803d08c2296c001809316362982004c01b00020064003c00114f6019c4fa8007054229b42968a6f149a44445298a5b11421ec440988c727ea1fac530400780360004004800700ce27d40bc8a7b0e3a0dc402a820114de293453391110cc20d1c45088a5003a43544398a5b21fa19fc530863721fe0cbc16d8273014229e2004c00320fd001e000806713ea001c536892314f214b453d89830aa605e438e8a6f149a009c888866114a61ebc4538077118e526c859800914c1001e00d800100b6260c00383710402091453780a303aa02bc831400780b6006c00082ef14f6260c2a9806713ea05e438e801500661d9c0038a710a52118c26a800b0cb6105445088270fba0fbc5298f870c9a1a3c48c83dc8017006c0008983002a001c53884d5245229ba001c01b0002005400184d5002629c400f839b00161bb4006800f21c6037c44c878929d629b2007c00114f1003600083868017000400d801f0736000c26a801314e20054251800b1cfe0034007840306fa094c612902d005e09d43ff8795008e014c8ae400f80ce008402c802301de411c01f81ad001e03547864023800229b4000863f14f1) (q (ReplayFast.packedGroup 2 0x568c5308025014a44b45264009803600045378007000600141a9806713ea0dd4164816500d22984008807f14e201341ad8a66800f0004001800506a6019c0e0829c800b000452d4003803600040038003000a0dc400b86d513061b5c38e806714ce27d45378a6d0076054c0bc85570e420eb401e8a5314b6) (ReplayFast.packedGroup 0 0x98001000e000c002806713ea002453c8031003a0d7400a80df14e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39895 : (runProg 6 (evenMask 217) (s39895,get4 s39895 0) p39895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h40 h56 h64 h76 h80 h96 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7712 u108 108),(R u1 Z3 1)⟩,⟨Z980,(R Z5090 u22 22),Z980,Z980⟩,⟨(R Z1920 u103 103),Z5777,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z6676,Z2628,Z2628⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3855,(R (R (R Z7802 u40 40) u64 64) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1304,Z5284,Z1304,Z1304⟩,⟨Z2152,Z6066,Z2152,Z2152⟩,⟨Z2893,(R (R Z6862 u40 40) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z469,(R (R (R Z4325 u22 22) u32 32) u96 96),Z469,Z469⟩,⟨(R u29 Z1471 29),(R Z5448 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R Z7143 u123 123),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4550 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,(R (R Z5603 u32 32) u96 96),Z1751,Z1751⟩,⟨(R u80 Z2476 80),Z6546,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,(R Z7494 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7740 u64 64),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z5133,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1960,Z5854,Z1960,Z1960⟩,⟨(R Z2680 u120 120),(R Z6723 u40 40),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7820 u108 108),(R u65 Z239 65)⟩,⟨Z1343,(R (R (R Z5332 u20 20) u23 23) u103 103),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6102,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2968,(R Z6900 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4380 u23 23) u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),(R Z5478 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z6372 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7170 u123 123),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,Z4600,Z750,Z750⟩,⟨Z1788,(R (R Z5660 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,(R Z7543 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R Z7757 u123 123),(R u65 Z64 65)⟩,⟨Z1131,Z5177,Z1131,Z1131⟩,⟨Z1989,Z5986,Z1989,Z1989⟩,⟨Z2768,(R Z6771 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R Z297 u72 72),Z4184,(R Z7844 u123 123),(R Z297 u72 72)⟩,⟨Z1369,(R (R (R Z5367 u20 20) u32 32) u96 96),Z1369,Z1369⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨Z2991,(R Z7011 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R Z537 u12 12),Z4476,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1552 u96 96),(R Z5527 u23 23),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2364 109),(R Z6420 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3208,(R Z7273 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R (R Z5715 u32 32) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R Z6612 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z7590 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7777 u108 108),(R u1 Z101 1)⟩,⟨Z1193,(R (R Z5236 u32 32) u96 96),Z1193,Z1193⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u56 Z2795 56),(R Z6840 u40 40),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u8 Z354 8),Z4248,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5402 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2256,Z6198,Z2256,Z2256⟩,⟨Z3018,(R Z7105 u123 123),Z3018,Z3018⟩⟩,⟨⟨Z564,(R (R Z4525 u32 32) u96 96),Z564,Z564⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5551 u23 23) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6514,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3296,(R Z7362 u40 40),Z3296,Z3296⟩⟩,⟨⟨Z927,Z4702,Z927,Z927⟩,⟨Z1860,(R (R Z5733 u32 32) u96 96),Z1860,Z1860⟩,⟨(R u49 Z2577 49),(R Z6638 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,(R Z7622 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R Z7717 u64 64) u108 108),(R u1 Z18 1)⟩,⟨Z986,(R Z5096 u22 22),Z986,Z986⟩,⟨Z1934,(R Z5794 u103 103),Z1934,Z1934⟩,⟨Z2662,(R Z6684 u123 123),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z182 76),Z3861,(R (R Z7806 u40 40) u123 123),(R u76 Z182 76)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨Z2159,(R Z6076 u108 108),Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6869,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z479,(R Z4332 u22 22),Z479,Z479⟩,⟨(R u29 Z1476 29),(R (R (R Z5454 u22 22) u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6274,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,(R Z7148 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R Z693 u16 16),(R Z4560 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,Z5611,Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7524 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7744 u40 40),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z5140 u32 32) u96 96) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1965,Z5890,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6738,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z258 8),(R Z3942 u103 103),(R (R Z7825 u108 108) u123 123),(R u8 Z258 8)⟩,⟨Z1349,(R Z5345 u20 20),Z1349,Z1349⟩,⟨Z2194,Z6118,Z2194,Z2194⟩,⟨Z2976,(R Z6984 u40 40),Z2976,Z2976⟩⟩,⟨⟨Z504,(R Z4420 u23 23),Z504,Z504⟩,⟨(R u93 Z1498 93),(R Z5488 u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6380,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,(R Z7187 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),Z4612,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1800,Z5669,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3427,(R Z7548 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7762 u64 64),(R u65 Z68 65)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨(R Z1998 u40 40),Z5994,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2778,(R Z6798 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4211 u32 32) u96 96),(R (R Z7852 u64 64) u123 123),(R u8 Z302 8)⟩,⟨Z1386,(R (R (R Z5372 u20 20) u32 32) u96 96),Z1386,Z1386⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z6162 u123 123),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z2995,(R Z7017 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z543 76),Z4507,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1569 29),(R (R (R Z5533 u23 23) u32 32) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3233 u64 64),(R (R Z7292 u64 64) u123 123),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z4656,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1834,(R (R Z5719 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R Z6620 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z7597 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7786 u64 64),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R Z5250 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6026 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R Z6847 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R Z4270 u20 20) u32 32) u96 96),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u76 Z1442 76),(R Z5416 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2266 u12 12),(R Z6206 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3052,Z7125,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4532 u32 32) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1712,(R (R Z5563 u23 23) u103 103),Z1712,Z1712⟩,⟨(R Z2433 u103 103),(R Z6528 u123 123),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3313 u96 96),(R (R Z7375 u40 40) u123 123),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z936,Z4723,Z936,Z936⟩,⟨(R Z1868 u108 108),(R (R Z5738 u32 32) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2587 49),(R (R Z6648 u108 108) u123 123),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3585,(R Z7690 u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7725 u123 123),(R u65 Z22 65)⟩,⟨Z1019,(R (R (R Z5104 u23 23) u32 32) u96 96),Z1019,Z1019⟩,⟨(R Z1947 u40 40),Z5816,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2669,(R Z6696 u123 123),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R (R Z7810 u40 40) u123 123),(R u1 Z195 1)⟩,⟨Z1328,(R (R (R (R Z5316 u20 20) u22 22) u32 32) u96 96),Z1328,Z1328⟩,⟨Z2179,Z6086,Z2179,Z2179⟩,⟨Z2949,(R Z6876 u123 123),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z488 76),(R Z4342 u22 22),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z5458 u22 22) u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z6290 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u108 108) u123 123),(R Z7152 u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z712 80),Z4572,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R Z6565 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,(R Z7531 u40 40),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7748 u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R Z5145 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,(R (R Z4146 u32 32) u96 96),(R (R Z7831 u64 64) u108 108),Z283⟩,⟨Z1354,(R Z5353 u20 20),Z1354,Z1354⟩,⟨Z2199,Z6130,Z2199,Z2199⟩,⟨Z2983,(R Z6994 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z529,Z4432,Z529,Z529⟩,⟨(R u29 Z1507 29),(R Z5507 u22 22),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3195,(R Z7249 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4620,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1814 u103 103),(R Z5681 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6596 u123 123),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3761,(R (R Z7769 u40 40) u108 108),Z87⟩,⟨(R Z1145 u88 88),(R Z5206 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2002 u40 40),(R Z6002 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2782 u120 120),(R Z6810 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z340,(R Z4223 u103 103),Z340,Z340⟩,⟨(R Z1409 u123 123),(R Z5380 u20 20),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨Z3000,(R Z7035 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4515 u32 32) u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1593 93),(R (R (R Z5537 u23 23) u32 32) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),(R Z6444 u123 123),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3246,(R Z7331 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z908 u22 22),Z4668,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1845,(R (R Z5724 u32 32) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2553 113),(R (R Z6624 u40 40) u123 123),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R Z7607 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R Z7793 u64 64),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5261 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2133,Z6036,Z2133,Z2133⟩,⟨(R (R Z2837 u103 103) u120 120),Z6853,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1449 76),(R Z5433 u22 22),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2298 45),Z6216,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3060,(R Z7129 u40 40),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4542 u32 32) u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1730,(R (R Z5587 u32 32) u96 96),Z1730,Z1730⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6537 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3317,(R (R Z7381 u108 108) u123 123),Z3317,Z3317⟩⟩,⟨⟨(R Z960 u20 20),Z4732,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z5744 u32 32) u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,Z7700,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R Z7733 u40 40),(R u65 Z26 65)⟩,⟨Z1029,(R (R Z5116 u32 32) u96 96),Z1029,Z1029⟩,⟨Z1953,Z5842,Z1953,Z1953⟩,⟨(R Z2676 u120 120),(R (R Z6710 u64 64) u123 123),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R (R Z7816 u40 40) u64 64),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5326 u20 20) u22 22),Z1335,Z1335⟩,⟨(R Z2184 u108 108),(R Z6094 u123 123),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2959,(R (R Z6883 u64 64) u123 123),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z496 76),(R Z4367 u22 22),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5463 u22 22) u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6364,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,(R (R Z7157 u64 64) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z745 u16 16),Z4588,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1770,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6570 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,(R (R Z7539 u40 40) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R (R Z7752 u108 108) u123 123),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5162,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u56 Z2736 56),Z6755,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z293,Z4156,(R Z7839 u64 64),Z293⟩,⟨Z1358,(R (R (R Z5363 u20 20) u32 32) u96 96),Z1358,Z1358⟩,⟨Z2209,(R Z6138 u40 40),Z2209,Z2209⟩,⟨Z2987,(R Z7002 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z533 u12 12),Z4458,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),(R (R (R Z5521 u23 23) u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3199,(R Z7266 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,(R (R Z5710 u32 32) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R (R Z6604 u40 40) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z7565 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7773 u40 40),(R u1 Z91 1)⟩,⟨Z1187,(R Z5223 u23 23),Z1187,Z1187⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6010,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2786 u120 120),Z6830,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4235,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,(R Z5388 u20 20),Z1413,Z1413⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨Z3009,(R Z7060 u40 40),Z3009,Z3009⟩⟩,⟨⟨Z554,(R (R (R Z4521 u32 32) u96 96) u103 103),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5543 u23 23) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),(R Z6502 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3261,(R Z7355 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z923,Z4683,Z923,Z923⟩,⟨Z1851,(R (R (R Z5729 u32 32) u96 96) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6632 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7615 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R (R Z7798 u40 40) u108 108),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z5266 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,Z6052,Z2146,Z2146⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6858 u40 40),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z455,(R Z4296 u20 20),Z455,Z455⟩,⟨(R u76 Z1459 76),(R Z5441 u22 22),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2306 45),(R Z6232 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,(R Z7137 u40 40),Z3067,Z3067⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4546 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1736,(R (R Z5599 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2469,(R Z6541 u108 108),Z2469,Z2469⟩,⟨Z3323,(R Z7387 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z969,Z5071,Z969,Z969⟩,⟨Z1894,(R (R Z5751 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R Z7707 u40 40),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7713 u108 108),(R u1 Z5 1)⟩,⟨Z981,(R (R (R Z5091 u22 22) u32 32) u96 96),Z981,Z981⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨(R u56 Z2639 56),Z6678,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u76 Z175 76),Z3856,(R Z7803 u40 40),(R u76 Z175 76)⟩,⟨Z1307,(R Z5291 u103 103),Z1307,Z1307⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R Z6863 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,(R (R (R Z4326 u22 22) u32 32) u96 96),Z476,Z476⟩,⟨(R u29 Z1472 29),(R Z5451 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R Z6262 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R (R Z7145 u40 40) u108 108),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4551 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1752,(R (R Z5605 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u80 Z2477 80),Z6548,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3331,(R Z7514 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7741 u40 40) u108 108),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z5135,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1962,Z5861,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6724 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3883,(R (R Z7821 u108 108) u123 123),Z244⟩,⟨Z1344,(R Z5340 u20 20),Z1344,Z1344⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z2970,(R Z6909 u40 40),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z501 76),(R Z4384 u23 23),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),(R Z5479 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z6374 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7171 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4602,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1789,(R (R Z5661 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,(R (R Z7544 u40 40) u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨Z1138,Z5184,Z1138,Z1138⟩,⟨Z1990,Z5988,Z1990,Z1990⟩,⟨Z2769,Z6774,Z2769,Z2769⟩⟩,⟨⟨Z298,Z4188,(R Z7846 u123 123),Z298⟩,⟨Z1370,(R (R (R Z5368 u20 20) u32 32) u96 96),Z1370,Z1370⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨Z2992,(R Z7013 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z539 76),Z4487,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1553,(R Z5529 u23 23),Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R Z6424 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,(R (R Z7277 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z5716 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2530 49),(R Z6614 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7591,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R (R Z7780 u108 108) u123 123),(R u1 Z102 1)⟩,⟨Z1194,Z5240,Z1194,Z1194⟩,⟨(R u45 Z2084 45),Z6020,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2801,(R Z6841 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4251,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5405 u20 20),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨Z2259,Z6200,Z2259,Z2259⟩,⟨Z3019,Z7119,Z3019,Z3019⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4527 u32 32) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5558 u23 23),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3302,Z7364,Z3302,Z3302⟩⟩,⟨⟨Z932,Z4703,Z932,Z932⟩,⟨Z1863,(R (R Z5735 u32 32) u96 96),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R Z6640 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,(R Z7625 u123 123),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7720,(R u65 Z19 65)⟩,⟨Z988,(R Z5099 u22 22),Z988,Z988⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨Z2663,(R Z6688 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u76 Z187 76),Z3866,(R (R Z7807 u40 40) u64 64),(R u76 Z187 76)⟩,⟨Z1323,(R (R (R Z5313 u20 20) u22 22) u23 23),Z1323,Z1323⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨(R u113 Z2939 113),Z6871,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4334 u22 22),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1483 29),(R (R (R Z5455 u22 22) u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6280,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3096,(R Z7149 u40 40),Z3096,Z3096⟩⟩,⟨⟨(R Z694 u16 16),Z4564,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1758,Z5614,Z1758,Z1758⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7745 u40 40),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),(R (R Z5141 u32 32) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6739,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4124,(R (R Z7826 u64 64) u108 108),(R u8 Z262 8)⟩,⟨Z1350,(R Z5349 u20 20),Z1350,Z1350⟩,⟨Z2196,Z6120,Z2196,Z2196⟩,⟨Z2978,(R Z6991 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z510,(R (R Z4425 u32 32) u96 96),Z510,Z510⟩,⟨(R u93 Z1499 93),(R Z5492 u22 22),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6382,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z7207 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z776,Z4615,Z776,Z776⟩,⟨Z1811,Z5671,Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3428,(R Z7549 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5192,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1999 u40 40),Z5996,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2779,(R Z6799 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4212 u32 32) u96 96),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1394,(R Z5375 u20 20),Z1394,Z1394⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z6164 u123 123),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z2996,(R Z7019 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z544 76),Z4511,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5534 u23 23) u32 32) u96 96) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z6436,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3234 u64 64),(R Z7312 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z4663,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1838,(R (R Z5720 u32 32) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R (R Z6621 u40 40) u123 123),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,(R Z7598 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,Z7788,(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R (R Z5258 u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6028 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6848 u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R (R (R Z4272 u20 20) u32 32) u96 96),Z406,Z406⟩,⟨Z1443,(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96),Z1443,Z1443⟩,⟨(R Z2267 u12 12),(R Z6208 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3054,(R Z7126 u123 123),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4534 u32 32) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1723,(R Z5574 u23 23),Z1723,Z1723⟩,⟨Z2435,(R Z6532 u64 64),Z2435,Z2435⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7376 u40 40) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4727,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1869 u108 108),(R (R Z5740 u32 32) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2588 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3586,Z7692,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7730 u123 123),(R u65 Z23 65)⟩,⟨Z1023,(R Z5106 u23 23),Z1023,Z1023⟩,⟨(R Z1948 u40 40),(R Z5820 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2670,(R Z6700 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R (R Z7811 u40 40) u64 64),(R u1 Z201 1)⟩,⟨Z1329,(R (R Z5317 u20 20) u22 22),Z1329,Z1329⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨Z2952,(R Z6877 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z489 76),(R Z4351 u22 22),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5459 u22 22) u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z6292 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3102 u108 108) u123 123),(R Z7153 u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z715,Z4583,Z715,Z715⟩,⟨Z1762,Z5644,Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R Z7532 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7749 u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5146 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1970,Z5962,Z1970,Z1970⟩,⟨(R u113 Z2726 113),Z6745,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z290,(R (R Z4147 u32 32) u96 96),(R (R (R Z7832 u64 64) u108 108) u123 123),Z290⟩,⟨Z1355,(R Z5357 u20 20),Z1355,Z1355⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨Z2984,Z6995,Z2984,Z2984⟩⟩,⟨⟨Z530,(R Z4440 u103 103),Z530,Z530⟩,⟨(R u29 Z1510 29),(R Z5508 u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R Z6396 u123 123),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3196,(R Z7256 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4623 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1815,(R Z5686 u103 103),Z1815,Z1815⟩,⟨Z2522,(R Z6598 u64 64),Z2522,Z2522⟩,⟨Z3454,(R Z7556 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7770 u40 40),Z88⟩,⟨Z1146,(R (R (R Z5211 u22 22) u32 32) u96 96),Z1146,Z1146⟩,⟨Z2067,(R Z6004 u108 108),Z2067,Z2067⟩,⟨(R Z2783 u120 120),(R Z6811 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z343,(R Z4224 u103 103),Z343,Z343⟩,⟨(R Z1410 u123 123),(R Z5381 u20 20),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨Z3003,(R (R Z7036 u64 64) u123 123),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4516 u32 32) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1594 93),(R (R (R Z5539 u23 23) u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z6448 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3258 u123 123),(R Z7345 u40 40),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z920,Z4671,Z920,Z920⟩,⟨Z1847,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R (R Z7610 u40 40) u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7795 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z5262 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6855 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4285 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1453 76),(R Z5434 u22 22),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2299 45),Z6220,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,(R Z7130 u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4543 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1733,Z5588,Z1733,Z1733⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6538 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3318,(R (R Z7382 u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z962 u23 23),(R Z5058 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1879 45),(R (R Z5745 u32 32) u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,(R Z7704 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7734 u108 108),(R u65 Z27 65)⟩,⟨Z1030,(R (R Z5127 u32 32) u96 96),Z1030,Z1030⟩,⟨Z1954,Z5844,Z1954,Z1954⟩,⟨(R Z2677 u120 120),(R (R Z6712 u64 64) u123 123),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R (R Z7817 u40 40) u64 64) u123 123),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z5328 u20 20) u23 23),Z1337,Z1337⟩,⟨(R Z2185 u108 108),(R Z6096 u123 123),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2962,Z6892,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4377 u23 23) u32 32) u96 96),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1491 93),(R Z5464 u22 22),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7162 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4592 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R (R Z5656 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R Z6572 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,(R Z7540 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R (R Z7753 u64 64) u108 108),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z5164,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨Z2742,(R Z6756 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u72 72),(R Z4160 u103 103),(R Z7840 u123 123),(R Z294 u72 72)⟩,⟨Z1359,(R (R (R Z5364 u20 20) u32 32) u96 96),Z1359,Z1359⟩,⟨Z2210,(R Z6139 u40 40),Z2210,Z2210⟩,⟨Z2988,(R Z7008 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4469 u32 32) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1534 93),(R Z5522 u23 23),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,(R Z7269 u40 40),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R (R Z5711 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z6606 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R (R Z7566 u64 64) u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R (R Z7774 u40 40) u123 123),(R u1 Z92 1)⟩,⟨Z1190,(R (R (R Z5224 u23 23) u32 32) u96 96),Z1190,Z1190⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6012,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2787,(R Z6831 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4243,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1417,(R Z5397 u20 20),Z1417,Z1417⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨Z3011,(R Z7087 u40 40),Z3011,Z3011⟩⟩,⟨⟨Z555,(R (R (R Z4522 u32 32) u96 96) u103 103),Z555,Z555⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u23 23),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),(R Z6504 u40 40),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3263 u123 123),Z7356,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z924,Z4684,Z924,Z924⟩,⟨Z1854,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2558 113),(R Z6633 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3521,(R (R Z7616 u108 108) u123 123),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R (R Z7799 u40 40) u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z5267 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2147,Z6058,Z2147,Z2147⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6859 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z459,(R Z4304 u20 20),Z459,Z459⟩,⟨(R Z1461 u96 96),(R Z5442 u22 22),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2312 45),Z6244,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3068,(R Z7138 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4547 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1737,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1737,Z1737⟩,⟨(R u80 Z2470 80),(R Z6542 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3324,(R Z7390 u123 123),Z3324,Z3324⟩⟩,⟨⟨Z970,(R (R Z5073 u20 20) u22 22),Z970,Z970⟩,⟨(R u109 Z1905 109),(R (R Z5752 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z6668 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3637,(R Z7709 u40 40),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7715 u108 108),(R u1 Z9 1)⟩,⟨Z983,(R Z5093 u22 22),Z983,Z983⟩,⟨Z1930,Z5787,Z1930,Z1930⟩,⟨(R u56 Z2645 56),Z6680,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u76 Z176 76),Z3857,(R Z7804 u40 40),(R u76 Z176 76)⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨Z2157,(R Z6070 u40 40),Z2157,Z2157⟩,⟨Z2916,(R Z6864 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z477,(R (R (R Z4327 u22 22) u32 32) u96 96),Z477,Z477⟩,⟨(R u29 Z1473 29),(R Z5452 u22 22),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R Z6268 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,(R Z7146 u40 40),Z3089,Z3089⟩⟩,⟨⟨Z671,(R (R Z4552 u32 32) u96 96),Z671,Z671⟩,⟨Z1753,(R (R Z5606 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u80 Z2481 80),Z6550,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3333,(R Z7515 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7742 u40 40),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R (R Z5138 u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1963,Z5866,Z1963,Z1963⟩,⟨(R u49 Z2687 49),(R Z6730 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3884,(R (R Z7822 u64 64) u108 108),Z247⟩,⟨Z1347,(R (R (R Z5341 u20 20) u32 32) u96 96),Z1347,Z1347⟩,⟨Z2191,Z6108,Z2191,Z2191⟩,⟨Z2973,(R Z6924 u40 40),Z2973,Z2973⟩⟩,⟨⟨Z502,(R (R Z4392 u23 23) u103 103),Z502,Z502⟩,⟨(R u93 Z1496 93),(R Z5480 u22 22),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z6376 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7172 u64 64) u123 123),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4603,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1791,(R (R Z5662 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6582,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,(R (R Z7545 u40 40) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7760,(R u65 Z66 65)⟩,⟨Z1139,Z5186,Z1139,Z1139⟩,⟨Z1993,Z5990,Z1993,Z1993⟩,⟨Z2770,(R Z6778 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4209 u32 32) u96 96),(R (R Z7848 u64 64) u123 123),(R Z299 u72 72)⟩,⟨Z1380,(R (R (R Z5370 u20 20) u32 32) u96 96),Z1380,Z1380⟩,⟨(R (R Z2236 u108 108) u123 123),Z6154,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z2993,(R (R Z7014 u40 40) u123 123),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z541 76),Z4492,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1565 29),(R Z5531 u23 23),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2381,Z6428,Z2381,Z2381⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1832,(R (R (R Z5717 u32 32) u96 96) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2531 49),(R Z6616 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7592,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7781 u64 64) u108 108),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),Z5245,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6022 u123 123),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2804,Z6842,Z2804,Z2804⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4254 u20 20) u22 22),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5407 u20 20),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R Z2264 u12 12),(R Z6202 u40 40),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3021,(R Z7120 u40 40),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4528 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5559 u23 23) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6520,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3311 u120 120),(R Z7369 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨(R Z1865 u108 108),(R (R Z5736 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2579 49),(R Z6644 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R (R Z7632 u64 64) u123 123),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7721 u123 123),(R u65 Z20 65)⟩,⟨Z1017,(R Z5100 u22 22),Z1017,Z1017⟩,⟨(R Z1945 u40 40),Z5800,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2664,Z6692,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u72 72),Z3868,(R Z7808 u40 40),(R Z190 u72 72)⟩,⟨Z1326,(R (R Z5314 u20 20) u22 22),Z1326,Z1326⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨(R Z2942 u123 123),(R Z6873 u64 64),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4336 u22 22),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5456 u22 22) u32 32) u96 96) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6284,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7150 u40 40) u123 123),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R Z695 u16 16),Z4566,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1759,Z5616,Z1759,Z1759⟩,⟨(R u49 Z2494 49),Z6560,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,Z7526,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R (R Z7746 u40 40) u123 123),(R u1 Z38 1)⟩,⟨Z1042,(R (R Z5142 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6740 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,(R Z4132 u22 22),(R (R Z7829 u64 64) u108 108),Z281⟩,⟨Z1351,(R Z5350 u20 20),Z1351,Z1351⟩,⟨Z2197,Z6126,Z2197,Z2197⟩,⟨Z2979,Z6992,Z2979,Z2979⟩⟩,⟨⟨Z512,(R (R Z4427 u32 32) u96 96),Z512,Z512⟩,⟨Z1500,(R Z5496 u22 22),Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6386,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),(R Z7219 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4616,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1812 u103 103),Z5674,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,(R (R Z7550 u108 108) u123 123),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7767 u64 64),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5197 u20 20) u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2000 u40 40),(R Z5998 u40 40),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2780,Z6801,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z309 8),Z4216,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1407,(R Z5376 u20 20),Z1407,Z1407⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6166 u64 64),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z2997,(R (R Z7021 u64 64) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z545 76),Z4512,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z5535 u23 23) u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),(R Z7313 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4664,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R Z1840 u40 40),(R (R Z5722 u32 32) u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2551 113),(R (R Z6622 u40 40) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R Z7604 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7789 u123 123),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R (R Z5259 u32 32) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2835 u120 120),(R Z6849 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4274 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1447 76),(R (R Z5422 u22 22) u23 23),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2268 u12 12),Z6212,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3055,(R Z7127 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4535 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1725,(R Z5576 u23 23),Z1725,Z1725⟩,⟨(R (R Z2456 u40 40) u64 64),Z6534,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7377 u108 108),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4728,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1870 u108 108),(R (R Z5741 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3587,(R Z7696 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7731 u64 64),(R u65 Z24 65)⟩,⟨Z1024,(R Z5108 u23 23),Z1024,Z1024⟩,⟨(R Z1950 u40 40),Z5840,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2674,(R Z6702 u123 123),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z207 1),Z3876,(R (R Z7814 u40 40) u64 64),(R u1 Z207 1)⟩,⟨Z1330,(R (R Z5320 u20 20) u22 22),Z1330,Z1330⟩,⟨Z2182,Z6090,Z2182,Z2182⟩,⟨Z2953,(R Z6880 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z491,(R Z4363 u22 22),Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R (R Z5461 u22 22) u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6360,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3103 u108 108) u123 123),(R Z7155 u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z722,Z4584,Z722,Z722⟩,⟨Z1763,(R (R Z5653 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z6567 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7750 u108 108),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,Z5964,Z1971,Z1971⟩,⟨Z2731,(R Z6746 u123 123),Z2731,Z2731⟩⟩,⟨⟨Z291,(R (R Z4148 u32 32) u96 96),Z7834,Z291⟩,⟨Z1356,(R Z5360 u20 20),Z1356,Z1356⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨Z2985,(R Z7000 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨(R u93 Z1531 93),(R (R (R Z5510 u23 23) u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z6400 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3197,(R Z7264 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4624 u103 103),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R Z1817 u103 103),Z5695,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R Z7559 u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7771 u40 40),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R Z5213 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6006,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2784 u120 120),Z6813,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4227,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1411 u123 123),(R Z5383 u20 20),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2245,Z6178,Z2245,Z2245⟩,⟨Z3005,(R Z7045 u40 40),Z3005,Z3005⟩⟩,⟨⟨Z550,(R (R Z4519 u32 32) u96 96),Z550,Z550⟩,⟨(R u93 Z1595 93),(R (R (R Z5540 u23 23) u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3259 u123 123),(R Z7352 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z921,Z4675,Z921,Z921⟩,⟨Z1848,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z6628 u40 40) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R (R Z7611 u40 40) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7796 u64 64) u123 123),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2138,Z6046,Z2138,Z2138⟩,⟨(R Z2839 u103 103),(R (R Z6856 u40 40) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4288 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1454,(R Z5436 u22 22),Z1454,Z1454⟩,⟨(R u45 Z2302 45),Z6224,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3062,Z7131,Z3062,Z3062⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4544 u32 32) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1734,Z5592,Z1734,Z1734⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6539 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨Z967,(R (R Z5062 u32 32) u96 96),Z967,Z967⟩,⟨(R u45 Z1885 45),(R (R Z5746 u32 32) u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R (R Z7705 u40 40) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,Z7735,(R u65 Z28 65)⟩,⟨Z1031,Z5129,Z1031,Z1031⟩,⟨Z1956,Z5850,Z1956,Z1956⟩,⟨Z2678,Z6721,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7818 u108 108),(R u65 Z232 65)⟩,⟨Z1341,(R (R (R (R Z5329 u20 20) u23 23) u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R Z6098 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2964,(R Z6893 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4378 u23 23) u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1492 93),(R Z5466 u22 22),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7165 u123 123),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4595,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1783,(R (R Z5657 u32 32) u96 96),Z1783,Z1783⟩,⟨(R u113 Z2511 113),(R Z6574 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R Z7541 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,Z7754,(R u65 Z62 65)⟩,⟨Z1091,(R Z5167 u103 103),Z1091,Z1091⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u56 Z2745 56),Z6758,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4164,(R Z7841 u64 64),(R Z295 u72 72)⟩,⟨Z1360,(R (R (R (R Z5365 u20 20) u32 32) u96 96) u103 103),Z1360,Z1360⟩,⟨Z2211,(R Z6142 u108 108),Z2211,Z2211⟩,⟨Z2989,(R (R Z7009 u40 40) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4472 u32 32) u96 96),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z5524 u23 23) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),Z6416,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3206,(R (R Z7270 u40 40) u123 123),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4640 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R (R Z5712 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z6608 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R Z7581 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R (R Z7775 u40 40) u64 64),(R u1 Z99 1)⟩,⟨Z1191,(R (R Z5227 u23 23) u103 103),Z1191,Z1191⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6014,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2789 56),(R Z6838 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4244,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5400 u20 20),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨Z2253,Z6194,Z2253,Z2253⟩,⟨Z3012,(R Z7088 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z557,(R (R (R Z4523 u32 32) u96 96) u103 103),Z557,Z557⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5548 u23 23),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6508 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3291,Z7357,Z3291,Z3291⟩⟩,⟨⟨Z925,Z4687,Z925,Z925⟩,⟨Z1856,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1856,Z1856⟩,⟨Z2575,(R Z6634 u108 108),Z2575,Z2575⟩,⟨Z3524,(R (R Z7617 u64 64) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3850,(R (R Z7800 u40 40) u108 108),Z139⟩,⟨(R u93 Z1293 93),Z5282,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6062,Z2150,Z2150⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6860 u40 40),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z465,(R (R Z4314 u22 22) u23 23),Z465,Z465⟩,⟨(R u29 Z1468 29),(R (R (R Z5443 u22 22) u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6252,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3072,Z7139,Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4548 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1749,(R (R Z5601 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u80 Z2471 80),(R Z6543 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,(R (R Z7397 u64 64) u123 123),Z3325,Z3325⟩⟩,⟨⟨Z971,(R (R (R Z5077 u20 20) u32 32) u96 96),Z971,Z971⟩,⟨(R u109 Z1906 109),Z5768,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6672 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R (R Z7710 u40 40) u123 123),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R (R Z7716 u108 108) u123 123),(R u1 Z11 1)⟩,⟨Z985,(R Z5095 u22 22),Z985,Z985⟩,⟨Z1931,Z5788,Z1931,Z1931⟩,⟨(R Z2652 u20 20),(R Z6682 u123 123),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u76 Z181 76),Z3860,(R Z7805 u40 40),(R u76 Z181 76)⟩,⟨Z1321,Z5302,Z1321,Z1321⟩,⟨Z2158,(R Z6074 u108 108),Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R (R (R Z4328 u22 22) u32 32) u96 96),Z478,Z478⟩,⟨(R u29 Z1475 29),(R Z5453 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3091,(R Z7147 u40 40),Z3091,Z3091⟩⟩,⟨⟨(R Z692 u16 16),Z4556,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1755,(R (R Z5607 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2482 u108 108),Z6552,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3335,(R Z7523 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7743 u40 40),Z35⟩,⟨Z1039,(R (R Z5139 u32 32) u96 96),Z1039,Z1039⟩,⟨Z1964,Z5868,Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z6734,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3885,(R Z7824 u108 108),(R u8 Z249 8)⟩,⟨Z1348,(R Z5342 u20 20),Z1348,Z1348⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨Z2975,(R Z6951 u40 40),Z2975,Z2975⟩⟩,⟨⟨Z503,(R Z4415 u23 23),Z503,Z503⟩,⟨(R u93 Z1497 93),(R (R Z5485 u22 22) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6378,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7180 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),Z4604,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3424,(R Z7547 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7761 u123 123),(R u65 Z67 65)⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨Z1996,Z5992,Z1996,Z1996⟩,⟨Z2777,Z6797,Z2777,Z2777⟩⟩,⟨⟨Z300,(R (R Z4210 u32 32) u96 96),(R (R Z7851 u64 64) u123 123),Z300⟩,⟨Z1383,(R (R (R Z5371 u20 20) u32 32) u96 96),Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z6156,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,(R (R Z7015 u40 40) u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z542 76),Z4504,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1566 29),(R (R (R Z5532 u23 23) u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6430,Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z7285 u123 123),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z883,Z4655,Z883,Z883⟩,⟨Z1833,(R (R Z5718 u32 32) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6618 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R Z7596 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R Z7785 u123 123),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R (R Z5247 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6024 u123 123),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6843,Z2828,Z2828⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4260 u20 20) u23 23),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1441,(R Z5415 u20 20),Z1441,Z1441⟩,⟨(R Z2265 u12 12),(R Z6204 u40 40),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3023,(R Z7121 u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4531 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5560 u23 23) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z6524,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7370 u40 40) u108 108),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z934,Z4707,Z934,Z934⟩,⟨(R Z1866 u108 108),(R (R Z5737 u32 32) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2586 49),(R (R Z6646 u108 108) u123 123),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3582,(R Z7689 u40 40),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨Z1018,(R Z5101 u22 22),Z1018,Z1018⟩,⟨(R Z1946 u40 40),Z5801,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2668,(R Z6694 u123 123),Z2668,Z2668⟩⟩,⟨⟨Z194,Z3873,(R Z7809 u40 40),Z194⟩,⟨Z1327,(R (R Z5315 u20 20) u22 22),Z1327,Z1327⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z2946,Z6875,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4340 u22 22) u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z5457 u22 22) u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6288 u123 123),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u123 123),(R (R Z7151 u40 40) u64 64),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u80 Z708 80),Z4568,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1760,(R Z5629 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2496 49),(R Z6564 u123 123),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R Z7530 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7747 u40 40) u64 64),(R u1 Z39 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5143 u32 32) u96 96),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R Z6741 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,(R (R Z4145 u32 32) u96 96),(R (R Z7830 u108 108) u123 123),Z282⟩,⟨Z1353,(R (R (R Z5352 u20 20) u32 32) u96 96),Z1353,Z1353⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨Z2982,(R Z6993 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z525,(R (R Z4428 u32 32) u96 96),Z525,Z525⟩,⟨(R u29 Z1506 29),(R Z5498 u22 22),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6388,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),(R Z7240 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4619,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1813 u103 103),Z5677,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2520 113),(R Z6594 u123 123),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,(R (R Z7551 u64 64) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R (R Z7768 u64 64) u123 123),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R Z5199 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2001 u40 40),(R Z6000 u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2781 u120 120),(R Z6805 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z318,Z4220,Z318,Z318⟩,⟨(R Z1408 u123 123),(R Z5379 u20 20),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R Z2241 u123 123),(R Z6168 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z2998,(R Z7029 u123 123),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4514 u32 32) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1592 93),(R (R (R Z5536 u23 23) u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),(R Z6442 u123 123),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3245,(R Z7318 u123 123),Z3245,Z3245⟩⟩,⟨⟨(R Z907 u20 20),Z4667,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1843 u40 40),(R (R Z5723 u32 32) u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2552 113),(R (R Z6623 u40 40) u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R (R Z7605 u40 40) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7790 u64 64),(R u65 Z118 65)⟩,⟨Z1200,(R (R (R Z5260 u32 32) u96 96) u103 103),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z6034,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6850,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1448,(R (R (R Z5432 u22 22) u32 32) u96 96),Z1448,Z1448⟩,⟨(R u45 Z2297 45),Z6214,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3056,Z7128,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4536 u32 32) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1729,(R Z5585 u23 23),Z1729,Z1729⟩,⟨(R (R Z2457 u16 16) u40 40),Z6536,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7378 u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4731,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1871,(R (R Z5742 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,(R Z7697 u40 40),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R (R Z7732 u64 64) u123 123),(R u65 Z25 65)⟩,⟨Z1025,(R Z5113 u23 23),Z1025,Z1025⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R Z2675 u120 120),(R Z6708 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R (R Z7815 u40 40) u123 123),(R u65 Z221 65)⟩,⟨Z1332,(R (R Z5321 u20 20) u22 22),Z1332,Z1332⟩,⟨(R Z2183 u108 108),Z6092,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2958,(R Z6882 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z495,(R Z4364 u22 22),Z495,Z495⟩,⟨(R u93 Z1489 93),(R (R (R Z5462 u22 22) u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6362,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u108 108),(R (R Z7156 u108 108) u123 123),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z724,Z4587,Z724,Z724⟩,⟨Z1765,(R (R Z5654 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,(R Z7538 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R Z7751 u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5158,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,Z5966,Z1972,Z1972⟩,⟨Z2734,(R Z6747 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4152,(R Z7835 u123 123),Z292⟩,⟨Z1357,(R Z5362 u20 20),Z1357,Z1357⟩,⟨Z2205,Z6136,Z2205,Z2205⟩,⟨Z2986,(R Z7001 u40 40),Z2986,Z2986⟩⟩,⟨⟨Z532,Z4452,Z532,Z532⟩,⟨(R u93 Z1532 93),(R Z5514 u23 23),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6408,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3198,(R (R Z7265 u40 40) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6602 u40 40) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7563 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7772 u40 40),(R u1 Z90 1)⟩,⟨Z1186,(R Z5220 u22 22),Z1186,Z1186⟩,⟨(R (R Z2078 u72 72) u103 103),Z6008,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2785,(R Z6817 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4231,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1412 u123 123),(R Z5387 u20 20),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2247,Z6180,Z2247,Z2247⟩,⟨Z3006,(R Z7051 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z551,(R (R Z4520 u32 32) u96 96),Z551,Z551⟩,⟨Z1659,(R (R (R Z5541 u23 23) u32 32) u96 96),Z1659,Z1659⟩,⟨(R u45 Z2396 45),Z6500,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3260 u123 123),(R Z7354 u40 40),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨Z1850,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6630 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7613 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R (R Z7797 u40 40) u108 108),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z5265 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u56 Z2841 56),(R Z6857 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4292 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1455 76),(R Z5438 u22 22),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2303 45),(R Z6228 u123 123),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3066,(R Z7136 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4545 u32 32) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1735,(R (R Z5598 u32 32) u96 96),Z1735,Z1735⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6540 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3320,(R Z7386 u123 123),Z3320,Z3320⟩⟩,⟨⟨Z968,Z5070,Z968,Z968⟩,⟨(R u45 Z1886 45),(R (R Z5750 u32 32) u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),Z6660,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R Z7706 u40 40),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,Z7736,(R u65 Z29 65)⟩,⟨Z1035,Z5132,Z1035,Z1035⟩,⟨Z1957,Z5851,Z1957,Z1957⟩,⟨(R Z2679 u120 120),Z6722,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R Z7819 u108 108),(R u65 Z233 65)⟩,⟨Z1342,(R (R Z5330 u20 20) u23 23),Z1342,Z1342⟩,⟨Z2187,(R Z6100 u64 64),Z2187,Z2187⟩,⟨Z2965,(R Z6894 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4379 u23 23) u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),(R Z5474 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z6370 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7167,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1786,(R (R Z5658 u32 32) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2512 113),(R Z6576 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,(R Z7542 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7756,(R u65 Z63 65)⟩,⟨Z1127,Z5176,Z1127,Z1127⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨(R u56 Z2748 56),Z6759,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4172,(R (R Z7842 u64 64) u123 123),(R Z296 u72 72)⟩,⟨Z1368,(R (R (R Z5366 u20 20) u32 32) u96 96),Z1368,Z1368⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨Z2990,(R Z7010 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R Z536 u12 12),Z4474,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1536 93),(R Z5526 u23 23),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6418 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,(R (R Z7271 u40 40) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4643 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R (R Z5714 u32 32) u96 96),Z1826,Z1826⟩,⟨(R u49 Z2528 49),(R Z6610 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7589 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7776 u108 108),(R u1 Z100 1)⟩,⟨Z1192,(R Z5232 u23 23),Z1192,Z1192⟩,⟨(R (R Z2082 u72 72) u120 120),Z6016,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 Z2793 56),Z6839,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4247,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5401 u20 20),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨Z2254,Z6196,Z2254,Z2254⟩,⟨Z3016,(R Z7099 u40 40),Z3016,Z3016⟩⟩,⟨⟨Z558,(R (R (R Z4524 u32 32) u96 96) u103 103),Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5550 u23 23),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6512,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,(R Z7361 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z926,Z4700,Z926,Z926⟩,⟨Z1857,(R (R Z5732 u32 32) u96 96),Z1857,Z1857⟩,⟨(R u49 Z2576 49),(R Z6636 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3564,Z7618,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R (R Z7801 u40 40) u108 108) u123 123),Z141⟩,⟨(R u93 Z1299 93),Z5283,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z6064,Z2151,Z2151⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z6861 u40 40) u123 123),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4316 u22 22) u23 23),Z466,Z466⟩,⟨(R u29 Z1469 29),(R Z5445 u22 22),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),Z7142,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4549 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1750,(R (R Z5602 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2475,(R Z6544 u108 108),Z2475,Z2475⟩,⟨Z3327,(R Z7493 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z979,(R Z5089 u22 22),Z979,Z979⟩,⟨(R u109 Z1917 109),Z5776,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2626 u123 123),Z6674,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3641,(R (R Z7711 u40 40) u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39895 ok39895)
