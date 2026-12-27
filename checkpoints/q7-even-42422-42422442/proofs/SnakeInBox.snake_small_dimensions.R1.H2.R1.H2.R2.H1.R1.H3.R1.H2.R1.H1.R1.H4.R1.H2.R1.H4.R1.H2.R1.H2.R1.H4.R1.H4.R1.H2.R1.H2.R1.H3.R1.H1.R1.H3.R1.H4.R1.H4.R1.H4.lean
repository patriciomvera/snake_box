import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s18665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962841096264) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 137997837058056) (lf 12282405043) (lf 12282405043)) (lf 16980353237) (lf 3473791)) (node (node (lf 13624254603) (lf 100067101491254) (lf 13624254603) (lf 13624254603)) (node (lf 12953559197) (lf 138001997414456) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 954870335466537012)) (node (node (lf 1237015) (lf 116559910174798) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 7674521155976508391444) (lf 57729796874249) (lf 57729796874249)) (lf 2056427) (lf 94569275555868)) (node (node (lf 1315106069256880132) (lf 963882483328925772) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14027423944) (lf 3293509) (lf 95668787200030))) (node (node (node (lf 1089541) (lf 112163072311372) (lf 1089541) (lf 1089541)) (node (lf 103915996881045) (lf 1130512367651176462) (lf 103915996881045) (lf 103915996881045)) (lf 8523603999) (lf 107212853477404)) (node (node (lf 918820095354028164) (lf 963882481986748492) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819292319) (lf 1130517868967493702) (lf 12819292319) (lf 12819292319)) (lf 139104127590605) (lf 116561118134339)) (node (node (lf 963870386419851410) (lf 9371765743541136310324) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 99740291179273090748661770) (lf 936856480001851448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2089153) (lf 1135001674567352348)) (node (node (lf 1324114368157466630) (lf 1144052856703139964) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12544200348022960848916) (lf 3408215) (lf 810743601041932318))) (node (node (node (lf 11074183301) (lf 1135019267558703180) (lf 11074183301) (lf 11074183301)) (node (lf 100617327796375) (lf 1130534358286712852) (lf 100617327796375) (lf 100617327796375)) (lf 1925351) (lf 1134993975838007326)) (node (node (lf 663567) (lf 819754099905314868) (lf 663567) (lf 663567)) (node (lf 46734412161093) (lf 1130534364192292972) (lf 46734412161093) (lf 46734412161093)) (lf 139654017663206) (lf 109964249792584)) (node (node (lf 1269907) (lf 963869282746941492) (lf 1269907) (lf 1269907)) (lf 130306155323533) (lf 3391773) (lf 810733701276532764)) (node (node (lf 92919873962120) (lf 117654187327566) (lf 92919873962120) (lf 92919873962120)) (lf 1761493) (lf 3195235) (lf 9371756724247253647390))) (node (node (node (lf 11208351879) (lf 116559910895700) (lf 11208351879) (lf 11208351879)) (node (lf 1548459) (lf 137999715991588) (lf 1548459) (lf 1548459)) (lf 7852564549) (lf 11543511107)) (node (node (lf 5704491029) (lf 1144014372588208182) (lf 5704491029) (lf 5704491029)) (node (lf 98531217821735768159698950) (lf 7674728314962298044424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 137455262646450) (lf 117654187327555)) (node (node (lf 8191210140077751713934) (lf 9371864823832450269238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100949364644900102929432590) (lf 3162407) (lf 9371846795140289593372)) (node (node (lf 1062944631225090188) (lf 16845275163) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728715) (lf 3277175) (lf 9371900839435329765406)))) (node (node (node (node (lf 1204357) (lf 139649655046270) (lf 1204357) (lf 1204357)) (node (lf 16308953267) (lf 1130494775330652172) (lf 16308953267) (lf 16308953267)) (lf 16980353181) (lf 107213927710748)) (node (node (lf 1946263563) (lf 1135007173199233078) (lf 1946263563) (lf 1946263563)) (node (lf 16980091061) (lf 138004547862584) (lf 16980091061) (lf 16980091061)) (lf 1621353597059760200) (lf 1144013269854871604)) (node (node (lf 3691175943) (lf 139649654702158) (lf 3691175943) (lf 3691175943)) (node (lf 114912455614661) (lf 936830093333495828) (lf 114912455614661) (lf 114912455614661)) (lf 14020088513050675216444) (lf 92369446502428)) (node (node (lf 125905692598437) (lf 116561118134350) (lf 125905692598437) (lf 125905692598437)) (lf 14027423944) (lf 3457353) (lf 95669055635486))) (node (node (node (lf 2483134469) (lf 138551351378044) (lf 2483134469) (lf 2483134469)) (node (lf 99517749035156) (lf 1071941932995690510) (lf 99517749035156) (lf 99517749035156)) (lf 139652943757470) (lf 1144021518205829148)) (node (node (lf 5301723143) (lf 138550008840270) (lf 5301723143) (lf 5301723143)) (node (lf 17114325151) (lf 138001997791302) (lf 17114325151) (lf 17114325151)) (lf 1135037413930598604) (lf 12885688387)) (node (node (lf 1543675913) (lf 963875885453852724) (lf 1543675913) (lf 1543675913)) (node (lf 1679437) (lf 7674737355146901635140) (lf 1679437) (lf 1679437)) (lf 3227907) (lf 918829991964803100)) (node (node (lf 127005338443943) (lf 1135017065582428232) (lf 127005338443943) (lf 127005338443943)) (lf 121510330671253) (lf 3359067) (lf 95668115456030))) (node (node (node (lf 2617319431) (lf 116559507619924) (lf 2617319431) (lf 2617319431)) (node (lf 104465887019158) (lf 1130494776001740822) (lf 104465887019158) (lf 104465887019158)) (lf 1990891) (lf 112163273637964)) (node (node (lf 663561) (lf 954862088726675508) (lf 663561) (lf 663561)) (node (lf 97926681115943859833552900) (lf 16845291636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1144045712696983726) (lf 112163273048140)) (node (node (lf 10478164998020038606868) (lf 1144013269855109172) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8707800064226900869260) (lf 3522845) (lf 7527091322972686172188)) (node (node (lf 1400875) (lf 139646433230926) (lf 1400875) (lf 1400875)) (lf 778333) (lf 3178857) (lf 918839887703670814))) (node (node (node (lf 13356032135) (lf 139649655079038) (lf 13356032135) (lf 13356032135)) (node (lf 2056383) (lf 137999716106276) (lf 2056383) (lf 2056383)) (lf 15906676901) (lf 12886327363)) (node (node (lf 99516339626131) (lf 117660630499414) (lf 99516339626131) (lf 99516339626131)) (node (lf 8486466154191170060422) (lf 936823496263729160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727329169461) (lf 138551552344160)) (node (node (lf 1573022) (lf 954863183003811894) (lf 1573022) (lf 1573022)) (lf 5436465229) (lf 3326247) (lf 963856087936253980)) (node (node (lf 96218744414351) (lf 1130485978969063432) (lf 96218744414351) (lf 96218744414351)) (lf 1810525) (lf 3219847) (lf 1134993975838244894)))) (node (node (node (node (lf 1204359) (lf 98967321575476) (lf 1204359) (lf 1204359)) (node (lf 33538930286629) (lf 137998105378828) (lf 33538930286629) (lf 33538930286629)) (lf 6510338127) (lf 105564056289308)) (node (node (lf 95118293049483) (lf 12886310990) (lf 95118293049483) (lf 95118293049483)) (node (lf 4228309023) (lf 891820483057057819) (lf 4228309023) (lf 4228309023)) (lf 15906726059) (lf 1144014369366499382)) (node (node (lf 118208171532435) (lf 1135024765519495254) (lf 118208171532435) (lf 118208171532435)) (node (lf 114912455614601) (lf 936838887815708708) (lf 114912455614601) (lf 114912455614601)) (lf 2089087) (lf 810742501396086812)) (node (node (lf 125906229502117) (lf 963886881375436884) (lf 125906229502117) (lf 125906229502117)) (lf 16309215443) (lf 3457357) (lf 900814494077878302))) (node (node (node (lf 4630814725) (lf 954873083440300104) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 1130493676355878932) (lf 31339772698647) (lf 31339772698647)) (lf 1585320401457348688) (lf 810734798842003486)) (node (node (lf 783713206178758790) (lf 1135023665873649748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 581699) (lf 1130533262801600592) (lf 581699) (lf 581699)) (lf 1957999) (lf 138551552901244)) (node (node (lf 1261038683465875464) (lf 918833286473154612) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 59928551661581) (lf 936857581124190278) (lf 59928551661581) (lf 59928551661581)) (lf 3416479) (lf 95667981385756)) (node (node (lf 100617059360903) (lf 954875277631717452) (lf 100617059360903) (lf 100617059360903)) (lf 65426780905495) (lf 3318163) (lf 1135002774213197854))) (node (node (node (lf 2617434119) (lf 138549740404832) (lf 2617434119) (lf 2617434119)) (node (lf 3825655861) (lf 1130517865746268182) (lf 3825655861) (lf 3825655861)) (lf 8929278100447367282850) (lf 12886311075)) (node (node (lf 12013723795) (lf 1144013273076580404) (lf 12013723795) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 7674485120582419595272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909417) (lf 117660831105102)) (node (node (lf 8117414155484147122316) (lf 963875885588070454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 61028331806791) (lf 3473695) (lf 819740900531290140)) (node (node (lf 15772000427) (lf 9372081013107238862932) (lf 15772000427) (lf 15772000427)) (lf 778315) (lf 3178869) (lf 918821191845249054))) (node (node (node (lf 110512261111941) (lf 98967589863476) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400987) (lf 936839987327189019) (lf 1400987) (lf 1400987)) (lf 7986815079) (lf 13087653984)) (node (node (lf 117108525670533) (lf 109962840358984) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729259987013) (lf 7674584201973245181964) (lf 57729259987013) (lf 57729259987013)) (lf 13798732086116386390070) (lf 1144052856904466556)) (node (node (lf 352291) (lf 1135007169977778230) (lf 352291) (lf 352291)) (lf 6510223439) (lf 3424567) (lf 9371900838335818137628)) (node (node (lf 855780147877691534) (lf 1130511267736879112) (lf 855780147877691534) (lf 855780147877691534)) (lf 6510321693) (lf 3441021) (lf 12886311080)))) (node (node (node (node (lf 1335435) (lf 954863187835650102) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 1130484879860072462) (lf 64324987297813) (lf 64324987297813)) (lf 8523604055) (lf 85767142006812)) (node (node (lf 112710479093893) (lf 138551351410812) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953575599) (lf 1130533261996294212) (lf 12953575599) (lf 12953575599)) (lf 8389501035) (lf 112163273834572)) (node (node (lf 118209782210711) (lf 1144052855495180412) (lf 118209782210711) (lf 118209782210711)) (node (lf 14027399305) (lf 8781587017975575740452) (lf 14027399305) (lf 14027399305)) (lf 14093884496544365527102) (lf 94568469610524)) (node (node (lf 8412526040113556504708) (lf 1135024766727454806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1744981) (lf 3277139) (lf 963864888861179934))) (node (node (node (lf 13221568645) (lf 1144024267790205000) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 1130512368053829652) (lf 65424633159703) (lf 65424633159703)) (lf 1892581) (lf 107212987547678)) (node (node (lf 95668115988614) (lf 1144031964640034902) (lf 95668115988614) (lf 95668115988614)) (node (lf 1630403) (lf 138004547862632) (lf 1630403) (lf 1630403)) (lf 8523735119) (lf 109956397858883)) (node (node (lf 237595) (lf 1135006070466002996) (lf 237595) (lf 237595)) (node (lf 130305886871693) (lf 114357128986704) (lf 130305886871693) (lf 130305886871693)) (lf 3383707) (lf 864790094971043868)) (node (node (lf 8486322024707295297670) (lf 1144026463994642508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14967038103) (lf 3473761) (lf 7527082316872943042590))) (node (node (node (lf 10134560903) (lf 100067236479030) (lf 10134560903) (lf 10134560903)) (node (lf 516123) (lf 137998776565782) (lf 516123) (lf 516123)) (lf 7047258181) (lf 13087637582)) (node (node (lf 1220629) (lf 100067235708982) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 675614717875765256) (lf 56630687948871) (lf 56630687948871)) (lf 893009) (lf 138551552344142)) (node (node (lf 10551960982613777399822) (lf 900819987475267638) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 61028197523471) (lf 3195173) (lf 954868684588482588)) (node (node (lf 130304812884133) (lf 1144052852273938528) (lf 130304812884133) (lf 130304812884133)) (lf 1810635) (lf 3342709) (lf 1134993975838097438))) (node (node (node (lf 900812293645844612) (lf 1135006073687605300) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8389107765) (lf 1130534359494672422) (lf 8389107765) (lf 8389107765)) (lf 7449927751) (lf 105565197197364)) (node (node (lf 954848892909928580) (lf 963882482120966220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729259986953) (lf 7674584203072756809742) (lf 57729259986953) (lf 57729259986953)) (lf 1040507) (lf 6715326497336932417564)) (node (node (lf 1400995) (lf 109964048465992) (lf 1400995) (lf 1400995)) (lf 663629) (lf 3350935) (lf 1134992876326617116)) (node (node (lf 1071961176664227982) (lf 137997836943368) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389369933) (lf 3359103) (lf 139649520828542))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161864351820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 1130481581190922252) (lf 12148170899) (lf 12148170899)) (lf 14832803997) (lf 3506559)) (node (node (lf 13624270987) (lf 954863188104085558) (lf 13624270987) (lf 13624270987)) (node (lf 16980123837) (lf 114354578456603) (lf 16980123837) (lf 16980123837)) (lf 16040911015) (lf 98962489499700)) (node (node (lf 2080563219) (lf 117659421818958) (lf 2080563219) (lf 2080563219)) (node (lf 12101424440460528091144) (lf 7674584206371291693076) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 2072701) (lf 810740302372831260)) (node (node (lf 10773348927598900822020) (lf 112163071721548) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14027423944) (lf 3342661) (lf 810740302507048990))) (node (node (node (lf 2483101701) (lf 12886278222) (lf 2483101701) (lf 2483101701)) (node (lf 846776247694688404) (lf 1130517865209397262) (lf 846776247694688404) (lf 846776247694688404)) (lf 17114587351) (lf 1134992876326379548)) (node (node (lf 918828891447050372) (lf 1135019267827138636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325175) (lf 138001997692998) (lf 17114325175) (lf 17114325175)) (lf 139104127590573) (lf 117660630409302)) (node (node (lf 963870385950048390) (lf 918839889180065844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15772262603) (lf 936857579513495608) (lf 15772262603) (lf 15772262603)) (lf 2072769) (lf 1144008873822109724)) (node (node (lf 10847144912192639614982) (lf 918844280381472840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12544308438262509879316) (lf 3424599) (lf 819750800296689694))) (node (node (node (lf 13221666949) (lf 1144026466813460556) (lf 13221666949) (lf 13221666949)) (node (lf 105015642742935) (lf 137998642348052) (lf 105015642742935) (lf 105015642742935)) (lf 1990887) (lf 1144001175226966046)) (node (node (lf 106505) (lf 105565197287476) (lf 106505) (lf 106505)) (node (lf 46734412128261) (lf 138004547928172) (lf 46734412128261) (lf 46734412128261)) (lf 1144045712696983726) (lf 112163272900684)) (node (node (lf 1269899) (lf 9298122882434240004148) (lf 1269899) (lf 1269899)) (lf 130305886822541) (lf 3440925) (lf 9297969746852769595420)) (node (node (lf 92919873962120) (lf 1135024762163740750) (lf 92919873962120) (lf 92919873962120)) (lf 1761481) (lf 3228003) (lf 7527091324072197799966))) (node (node (node (lf 13355835527) (lf 117659422523478) (lf 13355835527) (lf 13355835527)) (node (lf 2056381) (lf 1130533259848810532) (lf 2056381) (lf 2056381)) (lf 7852564517) (lf 13087637600)) (node (node (lf 5704687637) (lf 112163072360524) (lf 5704687637) (lf 5704687637)) (node (lf 127008023044231) (lf 882780300735184904) (lf 127008023044231) (lf 127008023044231)) (lf 68727329415221) (lf 117660831187030)) (node (node (lf 12953313437) (lf 100062001217590) (lf 12953313437) (lf 12953313437)) (lf 100949364644899552838074382) (lf 3211559) (lf 7896125283639350624284)) (node (node (lf 1062952877763674252) (lf 16845291547) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056403) (lf 3342711) (lf 963857188119035934)))) (node (node (node (node (lf 1335429) (lf 819754099502661684) (lf 1335429) (lf 1335429)) (node (lf 16308920467) (lf 137998104985612) (lf 16308920467) (lf 16308920467)) (lf 1135028616360984732) (lf 95668451639324)) (node (node (lf 1946263557) (lf 1144014372453990454) (lf 1946263557) (lf 1946263557)) (node (lf 12684992669) (lf 138004682096696) (lf 12684992669) (lf 12684992669)) (lf 7449976939) (lf 105565330628662)) (node (node (lf 5838921751) (lf 116559910273108) (lf 5838921751) (lf 5838921751)) (node (lf 13490512069) (lf 7674584207470803320854) (lf 13490512069) (lf 13490512069)) (lf 14020088513050138345532) (lf 1134999475544096796)) (node (node (lf 99517145063557) (lf 117660629778510) (lf 99517145063557) (lf 99517145063557)) (lf 1728595) (lf 3244363) (lf 810742501530304542))) (node (node (node (lf 4630618117) (lf 139650863005822) (lf 4630618117) (lf 4630618117)) (node (lf 846776247694688404) (lf 1130534357884059662) (lf 846776247694688404) (lf 846776247694688404)) (lf 1585320401457348688) (lf 92369580482590)) (node (node (lf 5301854223) (lf 139649520484430) (lf 5301854223) (lf 5301854223)) (node (lf 1581247) (lf 138001997807686) (lf 1581247) (lf 1581247)) (lf 1135037413930598572) (lf 13087801440)) (node (node (lf 3825393685) (lf 105565196648500) (lf 3825393685) (lf 3825393685)) (node (lf 59928820162629) (lf 891820485338775620) (lf 59928820162629) (lf 59928820162629)) (lf 3318163) (lf 95667981238300)) (node (node (lf 100616656707719) (lf 1144024264971386952) (lf 100616656707719) (lf 100616656707719)) (lf 990909030104334484) (lf 3391835) (lf 954858789118050334))) (node (node (node (lf 4764803079) (lf 1135023665605214292) (lf 4764803079) (lf 4764803079)) (node (lf 100617260679318) (lf 137998776074262) (lf 100617260679318) (lf 100617260679318)) (lf 1925315) (lf 116561320149076)) (node (node (lf 1225023080049508360) (lf 963869287981432884) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 117111747322053) (lf 5239505895649074839560) (lf 117111747322053) (lf 117111747322053)) (lf 7449976937) (lf 116553870327875)) (node (node (lf 10478164998020038606860) (lf 9372080995515052818484) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8707854109071898132620) (lf 3359007) (lf 819740899323330588)) (node (node (lf 1342130965958639626) (lf 1144052852273938510) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 761939) (lf 3211625) (lf 900806793335734302))) (node (node (node (lf 1122313) (lf 105565197271092) (lf 1122313) (lf 1122313)) (node (lf 1466539) (lf 137999849816102) (lf 1466539) (lf 1466539)) (lf 15369543845) (lf 13087801518)) (node (node (lf 117108525670547) (lf 12886327392) (lf 117108525670547) (lf 117108525670547)) (node (lf 1035945575395639430) (lf 936823497069035528) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13724904574675183108148) (lf 139646433230915)) (node (node (lf 1573020) (lf 963870382258569270) (lf 1573020) (lf 1573020)) (lf 5436465229) (lf 3244331) (lf 1134992876326469660)) (node (node (lf 131403384971431) (lf 1130494775062216712) (lf 131403384971431) (lf 131403384971431)) (lf 6510321749) (lf 3375485) (lf 1144001175227203614)))) (node (node (node (node (lf 1335431) (lf 1135006073419169844) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 1130533258238197772) (lf 31339638464533) (lf 31339638464533)) (lf 8523620447) (lf 105563585798172)) (node (node (lf 112710479093899) (lf 116561118855252) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341879) (lf 1130512371275055172) (lf 8523341879) (lf 8523341879)) (lf 16040943819) (lf 109964048269379)) (node (node (lf 118209782145171) (lf 1144031964774252630) (lf 118209782145171) (lf 118209782145171)) (node (lf 13490512009) (lf 7674728330355460833316) (lf 13490512009) (lf 13490512009)) (lf 14093884496544902529118) (lf 819749700650844188)) (node (node (lf 125906229436549) (lf 116561118232660) (lf 125906229436549) (lf 125906229436549)) (lf 14430134419) (lf 3490125) (lf 918828892587393054))) (node (node (node (lf 9463472261) (lf 963880282695057480) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 1130494775867523092) (lf 65424767508519) (lf 65424767508519)) (lf 193520556818512) (lf 819741998096760862)) (node (node (lf 86871016292486) (lf 1144030865128407124) (lf 86871016292486) (lf 86871016292486)) (node (lf 614467) (lf 1130534362313244752) (lf 614467) (lf 614467)) (lf 8523735147) (lf 139650862661699)) (node (node (lf 153933104447496) (lf 9298077846437966217268) (lf 153933104447496) (lf 153933104447496)) (node (lf 100344827939109294114947140) (lf 1062963868517335120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3449251) (lf 1135002774078980124)) (node (node (lf 127005875364007) (lf 9298113888429124780108) (lf 127005875364007) (lf 127005875364007)) (lf 12617996332616565440534) (lf 3375457) (lf 1144009973467955230))) (node (node (node (lf 4764917767) (lf 139649252048992) (lf 4764917767) (lf 4764917767)) (node (lf 171527639580724) (lf 137998776467478) (lf 171527639580724) (lf 171527639580724)) (lf 1876069) (lf 12886310979)) (node (node (lf 14161207443) (lf 105565331505206) (lf 14161207443) (lf 14161207443)) (node (lf 8412670170696942895236) (lf 7674512142180183867400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 909393) (lf 6443089987)) (node (node (lf 1302559) (lf 105565330866230) (lf 1302559) (lf 1302559)) (lf 44535523106831) (lf 3490079) (lf 9297978754052024352796)) (node (node (lf 11745452171) (lf 1135024762163822678) (lf 11745452171) (lf 11745452171)) (lf 104576584825608356753915930) (lf 3195253) (lf 9298077834343338311710))) (node (node (node (lf 92368171745412) (lf 954862088592457780) (lf 92368171745412) (lf 92368171745412)) (node (lf 2056363) (lf 1130517866820010022) (lf 2056363) (lf 2056363)) (lf 7047274567) (lf 138550143377532)) (node (node (lf 117110136348821) (lf 109962840506440) (lf 117110136348821) (lf 117110136348821)) (node (lf 40136939708425) (lf 8781587004781436207116) (lf 40136939708425) (lf 40136939708425)) (lf 13798700558169410289718) (lf 774706007795548188)) (node (node (lf 417827) (lf 1144014369366736950) (lf 417827) (lf 417827)) (lf 663631) (lf 3277113) (lf 963856088607408156)) (node (node (lf 1071961176664260774) (lf 891787497707888648) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6241820749) (lf 3473789) (lf 116559776645204)))) (node (node (node (node (lf 1597579) (lf 100066833203254) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 1130494775464869902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6376054815) (lf 107212853329948)) (node (node (lf 112711552835717) (lf 139650863038590) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953575583) (lf 1130534361507938372) (lf 12953575583) (lf 12953575583)) (lf 8389501005) (lf 12885540931)) (node (node (lf 118209782145159) (lf 7896026217641687826484) (lf 118209782145159) (lf 118209782145159)) (node (lf 936859236700815496) (lf 936838890231824420) (lf 936859236700815496) (lf 936859236700815496)) (lf 1148555359906676926) (lf 954857689472204828)) (node (node (lf 1368103) (lf 1144031965982212182) (lf 1368103) (lf 1368103)) (lf 64327135158341) (lf 3391829) (lf 94568603975710))) (node (node (node (lf 10000375941) (lf 112161460961356) (lf 10000375941) (lf 10000375941)) (node (lf 93694038668630720082395158) (lf 1130517865612050452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1925349) (lf 954849988058832926)) (node (node (lf 1006739465) (lf 138550008840288) (lf 1006739465) (lf 1006739465)) (node (lf 1663171) (lf 138004682096744) (lf 1663171) (lf 1663171)) (lf 69826438324303) (lf 109964249645128)) (node (node (lf 253979) (lf 954862083492184116) (lf 253979) (lf 253979)) (node (lf 130306155323589) (lf 8781713142954398154832) (lf 130306155323589) (lf 130306155323589)) (lf 3457297) (lf 7527082315773431414812)) (node (node (lf 92919941079177) (lf 9372081008709192351820) (lf 92919941079177) (lf 92919941079177)) (lf 14430036119) (lf 3490145) (lf 7896017198347805163550))) (node (node (node (lf 11208302727) (lf 12886327468) (lf 11208302727) (lf 11208302727)) (node (lf 1007679) (lf 137998776582166) (lf 1007679) (lf 1007679)) (lf 7047258149) (lf 116561320181844)) (node (node (lf 1946329107) (lf 963870387493060662) (lf 1946329107) (lf 1946329107)) (node (lf 56630151012359) (lf 7674584199774221926408) (lf 56630151012359) (lf 56630151012359)) (lf 860241) (lf 116554675683395)) (node (node (lf 10671546511) (lf 918834384776822838) (lf 10671546511) (lf 10671546511)) (lf 100949364644900102929465414) (lf 3260709) (lf 105563586035740)) (node (node (lf 130303739076749) (lf 137998104748044) (lf 130303739076749) (lf 130303739076749)) (lf 2056413) (lf 3162487) (lf 1144001175227056158))) (node (node (node (lf 109962438189190) (lf 1144013272942362676) (lf 109962438189190) (lf 109962438189190)) (node (lf 8389107741) (lf 137999850307622) (lf 8389107741) (lf 8389107741)) (lf 7986798663) (lf 105565196410932)) (node (node (lf 954862087519248530) (lf 112161863761996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 57729796874309) (lf 738668411193950222) (lf 57729796874309) (lf 57729796874309)) (lf 2072827) (lf 7526983236581629083676)) (node (node (lf 1466531) (lf 1144024269400817736) (lf 1466531) (lf 1466531)) (lf 6510223433) (lf 3547567) (lf 1144000075715575836)) (node (node (lf 8781505959233624260750) (lf 1130533257969762312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6241755165) (lf 3383707) (lf 98967724818484))))) (node (node (node (node (node (lf 1106053) (lf 11678318688) (lf 1106053) (lf 1106053)) (node (lf 16308936883) (lf 1130484879725854732) (lf 16308936883) (lf 16308936883)) (lf 16980353229) (lf 116561319460899)) (node (node (lf 7453250302387237781643) (lf 963870387358842934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685058221) (lf 138002668585016) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 107214464090164)) (node (node (lf 3691241495) (lf 11677728846) (lf 3691241495) (lf 3691241495)) (node (lf 12101532530700077023240) (lf 936830091722686484) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 14020088513050675347548) (lf 819747501627588636)) (node (node (lf 99517413531813) (lf 1135019269169315916) (lf 99517413531813) (lf 99517413531813)) (lf 1712332) (lf 3162439) (lf 918826693564137502))) (node (node (node (lf 4630585349) (lf 117660630450262) (lf 4630585349) (lf 4630585349)) (node (lf 103366241173668) (lf 137998239596558) (lf 103366241173668) (lf 103366241173668)) (lf 14967038111) (lf 1135014318951071772)) (node (node (lf 1171471) (lf 1144026467081896012) (lf 1171471) (lf 1171471)) (node (lf 12819226783) (lf 1130533262130511942) (lf 12819226783) (lf 12819226783)) (lf 130307497500845) (lf 117660831973462)) (node (node (lf 963870386419851398) (lf 105565196501044) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13758980235) (lf 114356189265976) (lf 13758980235) (lf 13758980235)) (lf 17047716032) (lf 810743600907714588)) (node (node (lf 100617059377319) (lf 918844281589432392) (lf 100617059377319) (lf 100617059377319)) (lf 117112149942421) (lf 3490135) (lf 105564794503198))) (node (node (node (lf 13221798021) (lf 11275075662) (lf 13221798021) (lf 13221798021)) (node (lf 855784546461073558) (lf 137998642364436) (lf 855784546461073558) (lf 855784546461073558)) (lf 1892547) (lf 11544101027)) (node (node (lf 5435924489) (lf 918833291707646004) (lf 5435924489) (lf 5435924489)) (node (lf 97926681079912863791333380) (lf 138004682145902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139654017663150) (lf 954875284275494988)) (node (node (lf 1286173) (lf 9371909858729212428340) (lf 1286173) (lf 1286173)) (lf 8707854109071898132676) (lf 3473693) (lf 9371756723147742019612)) (node (node (lf 11342758024) (lf 1144031961552699470) (lf 11342758024) (lf 11342758024)) (lf 1745097) (lf 3260771) (lf 819742000042917918))) (node (node (node (lf 11208417415) (lf 11678351456) (lf 11208417415) (lf 11208417415)) (node (lf 1564851) (lf 1130534359360454692) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 138551552737404)) (node (node (lf 29139004465157) (lf 12886327374) (lf 29139004465157) (lf 29139004465157)) (node (lf 963880284776317062) (lf 7674737322161552801800) (lf 963880284776317062) (lf 963880284776317062)) (lf 68727329300565) (lf 138549404860512)) (node (node (lf 1294492) (lf 1135007169977630774) (lf 1294492) (lf 1294492)) (lf 1712209) (lf 3260711) (lf 9298077833243826683932)) (node (node (lf 8707709974640019669132) (lf 1130480481410842632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2056395) (lf 3449251) (lf 9298122870339612098590)))) (node (node (node (node (lf 1597573) (lf 900818892795478068) (lf 1597573) (lf 1597573)) (node (lf 8929043885775664726162) (lf 1130512367516958732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826911) (lf 107214061928476)) (node (node (lf 5167489029) (lf 109964049088584) (lf 5167489029) (lf 5167489029)) (node (lf 16980091053) (lf 16845275192) (lf 16980091053) (lf 16980091053)) (lf 16040960235) (lf 107215270101046)) (node (node (lf 47832447049751) (lf 1135023666007867476) (lf 47832447049751) (lf 47832447049751)) (node (lf 110514274869385) (lf 936831191234314262) (lf 110514274869385) (lf 110514274869385)) (lf 16980484317) (lf 1144006674798854172)) (node (node (lf 125906229469349) (lf 12885688398) (lf 125906229469349) (lf 125906229469349)) (lf 5839167571) (lf 3375437) (lf 819749700785061918))) (node (node (node (lf 2483200005) (lf 918844286421270600) (lf 2483200005) (lf 2483200005)) (node (lf 103366241058964) (lf 137998239711246) (lf 103366241058964) (lf 103366241058964)) (lf 1585320401457348688) (lf 94568603738142)) (node (node (lf 96217938911371) (lf 963886880033259604) (lf 96217938911371) (lf 96217938911371)) (node (lf 1597507) (lf 114356189265947) (lf 1597507) (lf 1597507)) (lf 1067481769849749676) (lf 138551351337084)) (node (node (lf 3825393673) (lf 1144019870549000244) (lf 3825393673) (lf 3825393673)) (node (lf 44535388872717) (lf 936856481612562500) (lf 44535388872717) (lf 44535388872717)) (lf 3326211) (lf 954858788983832604)) (node (node (lf 127005875314855) (lf 1135019264605536332) (lf 127005875314855) (lf 127005875314855)) (lf 1761367) (lf 3440987) (lf 963865988372807710))) (node (node (node (lf 2617368583) (lf 117659019247702) (lf 2617368583) (lf 2617368583)) (node (lf 104465886920854) (lf 1130511268676403222) (lf 104465886920854) (lf 104465886920854)) (lf 1925283) (lf 13087604832)) (node (node (lf 10134659219) (lf 98967724228660) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289221) (lf 7674476113383164837896) (lf 117111747289221) (lf 117111747289221)) (lf 909421) (lf 116561319460942)) (node (node (lf 10537312397) (lf 918839889314283574) (lf 10537312397) (lf 10537312397)) (lf 8707854107422429315212) (lf 3408159) (lf 7822239228152575868956)) (node (node (lf 11745468587) (lf 1135023662652194900) (lf 11745468587) (lf 11745468587)) (lf 761931) (lf 3285391) (lf 918821190637289502))) (node (node (node (lf 598025) (lf 900818893063913524) (lf 598025) (lf 598025)) (node (lf 1466523) (lf 1130511269750145062) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 13087653966)) (node (node (lf 117110136283283) (lf 138551351427196) (lf 117110136283283) (lf 117110136283283)) (node (lf 1646665) (lf 936823497203253256) (lf 1646665) (lf 1646665)) (lf 69826975260759) (lf 139651063988320)) (node (node (lf 303139) (lf 9298122883533751631926) (lf 303139) (lf 303139)) (lf 5436465225) (lf 3375413) (lf 954848889352650780)) (node (node (lf 131403384971407) (lf 137997836550152) (lf 131403384971407) (lf 131403384971407)) (lf 6510321741) (lf 3391869) (lf 9372080983420424912926)))) (node (node (node (node (lf 1597575) (lf 1144013272673927220) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 1130534357749841932) (lf 64325255864357) (lf 64325255864357)) (lf 6510338079) (lf 107215269888028)) (node (node (lf 112711552835723) (lf 117660630483030) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341855) (lf 1130517868833275972) (lf 8523341855) (lf 8523341855)) (lf 9224444023324234301610) (lf 109964250579016)) (node (node (lf 100615985488007) (lf 138550143058016) (lf 100615985488007) (lf 100615985488007)) (node (lf 14027399365) (lf 7674737337554715590692) (lf 14027399365) (lf 14027399365)) (lf 14093884496544902529086) (lf 105564660269084)) (node (node (lf 8412490009117514285188) (lf 1144030866470584404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16309182611) (lf 3359055) (lf 94568603828254))) (node (node (node (lf 10000343173) (lf 109962437853256) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 137998641856532) (lf 65424767508503) (lf 65424767508503)) (lf 193520556802128) (lf 105563720015902)) (node (node (lf 95667109314694) (lf 117659287683158) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 138002668879952) (lf 680003) (lf 680003)) (lf 8523735143) (lf 139651064529022)) (node (node (lf 153935386165268) (lf 9371864822732938641460) (lf 153935386165268) (lf 153935386165268)) (node (lf 100344237589254090412032012) (lf 1071971067906293840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3482023) (lf 1144009973333737500)) (node (node (lf 8486285992611741450374) (lf 9298122895628379537484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12618104422856248672278) (lf 3408225) (lf 6715425577628246376478))) (node (node (node (lf 4765048839) (lf 1144052855092527228) (lf 4765048839) (lf 4765048839)) (node (lf 516157) (lf 1130533258909286422) (lf 516157) (lf 516157)) (lf 7315726437) (lf 13087801516)) (node (node (lf 14161436819) (lf 900819992709759030) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 675614714654539784) (lf 1630279) (lf 1630279)) (lf 7315726417) (lf 13087014990)) (node (node (lf 10551960965571011592206) (lf 1135012671428460598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 61028331806735) (lf 3522847) (lf 9371765730346996776988)) (node (node (lf 15772016811) (lf 1144031961552781398) (lf 15772016811) (lf 15772016811)) (lf 1827037) (lf 3277173) (lf 9371864810638310735902))) (node (node (node (lf 109960357789828) (lf 963869287847215156) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150015983770) (lf 137999850209318) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047274535) (lf 138551552753788)) (node (node (lf 117110136283269) (lf 1135017068938100808) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729796874311) (lf 936825696226508812) (lf 57729796874311) (lf 57729796874311)) (lf 2056315) (lf 783713207050289180)) (node (node (lf 1351843) (lf 9372080996614564446262) (lf 1351843) (lf 1351843)) (lf 6510223437) (lf 3359035) (lf 9298122869240100470812)) (node (node (lf 1071952929991475342) (lf 1130512367248523272) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8389369941) (lf 3506557) (lf 11544100960)))) (node (node (node (node (lf 1597587) (lf 1135007172930797622) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 137998239203342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8523604047) (lf 954848888547205148)) (node (node (lf 112711552966797) (lf 109962706288712) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114341567) (lf 138001863573572) (lf 17114341567) (lf 17114341567)) (lf 139104127639725) (lf 13087801422)) (node (node (lf 819742003734659206) (lf 819754094670823476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663051) (lf 936838890366042148) (lf 1663051) (lf 1663051)) (lf 2089213) (lf 963864888726962204)) (node (node (lf 1324087979878400006) (lf 138551351017568) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 64327135043605) (lf 3424597) (lf 1135001674701570078))) (node (node (node (lf 11074117765) (lf 954875282463555660) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 137998642249748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1876163) (lf 86867861594142)) (node (node (lf 122893) (lf 139649520484448) (lf 122893) (lf 122893)) (node (lf 1728707) (lf 16845275240) (lf 1728707) (lf 1728707)) (lf 140203773485231) (lf 954873085252239432)) (node (node (lf 1286299) (lf 9298113875234985246772) (lf 1286299) (lf 1286299)) (node (lf 114912724033677) (lf 114357129085008) (lf 114912724033677) (lf 114912724033677)) (lf 3424537) (lf 810733700068573212)) (node (node (lf 92919873962120) (lf 116554675683406) (lf 92919873962120) (lf 92919873962120)) (lf 999917328870719638) (lf 3514795) (lf 810734800788160542))) (node (node (node (lf 13355786375) (lf 112161864384588) (lf 13355786375) (lf 13355786375)) (node (lf 94905178124558540946620442) (lf 1130494776941264932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315693637) (lf 11543511075)) (node (node (lf 29139004465171) (lf 100067235856438) (lf 29139004465171) (lf 29139004465171)) (node (lf 98531217785703672605851654) (lf 936823494652919816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986913395) (lf 116561319559252)) (node (node (lf 12819095703) (lf 918834385984782390) (lf 12819095703) (lf 12819095703)) (lf 100948774286038799349235726) (lf 3309861) (lf 1144019868938387484)) (node (node (lf 846771849111306380) (lf 137998641618964) (lf 846771849111306380) (lf 846771849111306380)) (lf 1827019) (lf 3211639) (lf 954849988864278558))) (node (node (node (lf 109962438189188) (lf 105565331488822) (lf 109962438189188) (lf 109962438189188)) (node (lf 12953559221) (lf 137999850324006) (lf 12953559221) (lf 12953559221)) (lf 7986798631) (lf 107215270084660)) (node (node (lf 954862087049461892) (lf 1135019267961356364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120437257) (lf 936826793187803150) (lf 44535120437257) (lf 44535120437257)) (lf 2089211) (lf 7822131141761518780444)) (node (node (lf 1351717) (lf 112163071574092) (lf 1351717) (lf 1351717)) (lf 6510223433) (lf 3178821) (lf 9372080982320913285148)) (node (node (lf 1466419) (lf 1130534357481406472) (lf 1466419) (lf 1466419)) (lf 8389369885) (lf 3408255) (lf 100067236446262))))) (node (node (node (node (node (lf 1138821) (lf 138550143418492) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1130485979237498892) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 711654507528044572)) (node (node (lf 1155085) (lf 100067101638710) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 16845176888) (lf 12685058205) (lf 12685058205)) (lf 130857387475110) (lf 1135014320561684532)) (node (node (lf 5838725143) (lf 138550143057998) (lf 5838725143) (lf 5838725143)) (node (lf 12101532530700077006856) (lf 81370840236052) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 14020088513050675347516) (lf 954855490448949276)) (node (node (lf 95119098552453) (lf 1144026468424073292) (lf 95119098552453) (lf 95119098552453)) (lf 1712328) (lf 3293511) (lf 92369580720158))) (node (node (node (lf 1409392645) (lf 12886278240) (lf 1409392645) (lf 1409392645)) (node (lf 103366241173652) (lf 1130533258372415502) (lf 103366241173652) (lf 103366241173652)) (lf 17114587295) (lf 1144000075715338268)) (node (node (lf 2080497675) (lf 11543511118) (lf 2080497675) (lf 2080497675)) (node (lf 17114325167) (lf 1130534361642156102) (lf 17114325167) (lf 17114325167)) (lf 139104127393965) (lf 12886237280)) (node (node (lf 7896026205551422750854) (lf 954868686199095348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1053954476615417994) (lf 114357128790072) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3187075) (lf 819750800162471964)) (node (node (lf 96218610196615) (lf 109957605867592) (lf 96218610196615) (lf 96218610196615)) (lf 14295802005) (lf 3539287) (lf 918829992099020830))) (node (node (node (lf 1105927) (lf 138549740404814) (lf 1105927) (lf 1105927)) (node (lf 104465887019174) (lf 1130493676490096662) (lf 104465887019174) (lf 104465887019174)) (lf 1892515) (lf 13087801512)) (node (node (lf 663565) (lf 98967724081204) (lf 663565) (lf 663565)) (node (lf 97926681115941660810297348) (lf 138004682162286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139654017630382) (lf 112161125564492)) (node (node (lf 10478164980977407000588) (lf 1135006070466150452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8117504253868195217548) (lf 3490077) (lf 7379517370382741323804)) (node (node (lf 11342741640) (lf 138546787385422) (lf 11342741640) (lf 11342741640)) (lf 14363033800) (lf 3342691) (lf 9297978755151535980574))) (node (node (node (lf 13355901063) (lf 138550143451260) (lf 13355901063) (lf 13355901063)) (node (lf 1564843) (lf 137999716089892) (lf 1564843) (lf 1564843)) (lf 15906676933) (lf 12886327459)) (node (node (lf 46732801187861) (lf 116561118871636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035937878814244998) (lf 891787499989942280) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727329300533) (lf 138546787385411)) (node (node (lf 12886196380) (lf 1144014369366589494) (lf 12886196380) (lf 12886196380)) (lf 53331750412365) (lf 3309863) (lf 9371864809538799108124)) (node (node (lf 1062952877763625100) (lf 1130484879457419272) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9224371956932425629850) (lf 3187075) (lf 9371909846634584522782)))) (node (node (node (node (lf 1138823) (lf 918833291304992820) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 1130517865075179532) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 878301993364799516)) (node (node (lf 5167620109) (lf 112163072344140) (lf 5167620109) (lf 5167620109)) (node (lf 16980091037) (lf 16845291576) (lf 16980091037) (lf 16980091037)) (lf 15906726091) (lf 1135014320695902262)) (node (node (lf 100615985488019) (lf 117659421900886) (lf 100615985488019) (lf 100615985488019)) (node (lf 14027399367) (lf 7674593222366639472676) (lf 14027399367) (lf 14027399367)) (lf 1139548160517701820) (lf 95669055619100)) (node (node (lf 99517413499013) (lf 138551351017550) (lf 99517413499013) (lf 99517413499013)) (lf 102158438002440724053245970) (lf 3391821) (lf 105564660285470))) (node (node (node (lf 4630683653) (lf 109962437705800) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1130485979774369812) (lf 1499191) (lf 1499191)) (lf 193520556818524) (lf 107214061944862)) (node (node (lf 96217938911367) (lf 116559776055380) (lf 96217938911367) (lf 96217938911367)) (node (lf 565315) (lf 138002668781648) (lf 565315) (lf 565315)) (lf 9298226494919463764140) (lf 138551351017539)) (node (node (lf 3825377289) (lf 900818887963639860) (lf 3825377289) (lf 3825377289)) (node (lf 59928820162573) (lf 8781587035567761784900) (lf 59928820162573) (lf 59928820162573)) (lf 3350935) (lf 963865988238589980)) (node (node (lf 127004935774343) (lf 1144026463994495052) (lf 127004935774343) (lf 127004935774343)) (lf 65426781003847) (lf 3539291) (lf 95668115603486))) (node (node (node (lf 4764852231) (lf 1144031964371599446) (lf 4764852231) (lf 4764852231)) (node (lf 855784546461073558) (lf 1130512368188047382) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990851) (lf 11678351395)) (node (node (lf 12013707411) (lf 1135006073821823028) (lf 12013707411) (lf 12013707411)) (node (lf 7822338331541218279556) (lf 639585917635510280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449944145) (lf 117653516173379)) (node (node (lf 14832345229) (lf 105565330718774) (lf 14832345229) (lf 14832345229)) (lf 8707854109071898083468) (lf 3440927) (lf 7896026204447548293148)) (node (node (lf 11611234443) (lf 1144030862041153620) (lf 11611234443) (lf 11611234443)) (lf 778323) (lf 3482023) (lf 7896125284738862252062))) (node (node (node (lf 110512261111943) (lf 918833291573428276) (lf 110512261111943) (lf 110512261111943)) (node (lf 2056371) (lf 1130512369261789222) (lf 2056371) (lf 2056371)) (lf 7449944167) (lf 117660831826006)) (node (node (lf 99516339626117) (lf 139650863054974) (lf 99516339626117) (lf 99516339626117)) (node (lf 44535120453701) (lf 7674485122781442850828) (lf 44535120453701) (lf 44535120453701)) (lf 69826975031351) (lf 1144052852273938499)) (node (node (lf 319523) (lf 9371909859828724056118) (lf 319523) (lf 319523)) (lf 6510223439) (lf 3424565) (lf 9298113862040845713436)) (node (node (lf 131403384938639) (lf 882780298318929928) (lf 131403384938639) (lf 131403384938639)) (lf 8389402717) (lf 3416479) (lf 98967590600756)))) (node (node (node (node (lf 1204363) (lf 900819992307105846) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 137998105477132) (lf 64325255864341) (lf 64325255864341)) (lf 6376054863) (lf 900805692213452828)) (node (node (lf 95118293049477) (lf 12886311008) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953575607) (lf 138001863475268) (lf 12953575607) (lf 12953575607)) (lf 1941613) (lf 112163071557699)) (node (node (lf 118208171532423) (lf 139649654702176) (lf 118208171532423) (lf 118208171532423)) (node (lf 13490495625) (lf 936838889426518052) (lf 13490495625) (lf 13490495625)) (lf 14093884496544902398014) (lf 918828892453175324)) (node (node (lf 8412526037914533249156) (lf 117660629860438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8929188018558074372242) (lf 3457359) (lf 954857689606422558))) (node (node (node (lf 11074084997) (lf 1135017068535447624) (lf 11074084997) (lf 11074084997)) (node (lf 65425170161703) (lf 1130511268542185492) (lf 65425170161703) (lf 65425170161703)) (lf 106994141370981130044981282) (lf 918821190502998046)) (node (node (lf 95668115988618) (lf 1135024765385277526) (lf 95668115988618) (lf 95668115988618)) (node (lf 1614019) (lf 138002668896336) (lf 1614019) (lf 1614019)) (lf 7449927759) (lf 918844288233209928)) (node (node (lf 153935386165256) (lf 98962489589812) (lf 153935386165256) (lf 153935386165256)) (node (lf 100344827939109294114947084) (lf 114356994768976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3514795) (lf 6715425576528734748700)) (node (node (lf 8486322021408760414342) (lf 9371909871923351961676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14430134423) (lf 3440993) (lf 864790095105261598))) (node (node (node (lf 9597689991) (lf 98967724851252) (lf 9597689991) (lf 9597689991)) (node (lf 499739) (lf 1130534358420930582) (lf 499739) (lf 499739)) (lf 7852597349) (lf 112163273670732)) (node (node (lf 7748434236364146507923) (lf 918834391219273782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834058006599) (lf 7674521149379438624776) (lf 47834058006599) (lf 47834058006599)) (lf 893033) (lf 138546787237955)) (node (node (lf 10551960982613777399830) (lf 1144019870683217974) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 43435743043599) (lf 3178789) (lf 918839887569453084)) (node (node (lf 130303739125925) (lf 9372081014206750490710) (lf 130303739125925) (lf 130303739125925)) (lf 1810643) (lf 3309941) (lf 86867861684254))) (node (node (node (lf 900812293645844612) (lf 98967590010932) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094074909) (lf 1130533259983028262) (lf 4094074909) (lf 4094074909)) (lf 7986864231) (lf 139651064381566)) (node (node (lf 810733704834072708) (lf 954875282866208844) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 44535120453641) (lf 7674512145478718750734) (lf 44535120453641) (lf 44535120453641)) (lf 1024123) (lf 6641539521041959993372)) (node (node (lf 1368227) (lf 918844288031883336) (lf 1368227) (lf 1368227)) (lf 6510223437) (lf 3391803) (lf 9371909845535072895004)) (node (node (lf 1071961176664260750) (lf 1130517864806744072) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6241820701) (lf 3539325) (lf 138550009200764)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014372185554998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517816152213) (lf 1130511268139532302) (lf 99517816152213) (lf 99517816152213)) (lf 6375989279) (lf 85768349966364)) (node (node (lf 774704907278172292) (lf 112161729396812) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819292335) (lf 138001863589956) (lf 12819292335) (lf 12819292335)) (lf 130307900154029) (lf 116561118781524)) (node (node (lf 963857191810515078) (lf 9297978767246163886132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5302231115) (lf 7674737338654227218470) (lf 5302231115) (lf 5302231115)) (lf 17114833089) (lf 94568469757980)) (node (node (lf 1324114369164140578) (lf 139650862661728) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 12544308438262509879364) (lf 3359063) (lf 1144008873956327454))) (node (node (node (lf 13221601413) (lf 112161461108812) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730988573316399126) (lf 1130533258775068692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1876131) (lf 107212987695134)) (node (node (lf 122889) (lf 1144052855360962684) (lf 122889) (lf 122889)) (node (lf 1613893) (lf 16845291624) (lf 1613893) (lf 1613893)) (lf 140203773452463) (lf 109957605818435)) (node (node (lf 1302683) (lf 9371900851529957670964) (lf 1302683) (lf 1302683)) (lf 121510062301325) (lf 3375389) (lf 7896017197248293535772)) (node (node (lf 11342758052) (lf 1135023662652096590) (lf 11342758052) (lf 11342758052)) (lf 14430150857) (lf 3162467) (lf 9297969747952281223198))) (node (node (node (lf 10134610055) (lf 11678351438) (lf 10134610055) (lf 10134610055)) (node (lf 1548467) (lf 137999715598372) (lf 1548467) (lf 1548467)) (lf 7315693605) (lf 11544060000)) (node (node (lf 3557007381) (lf 1135007173333450806) (lf 3557007381) (lf 3557007381)) (node (lf 98531217821732469624815622) (lf 7305793433487435923464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16309182643) (lf 1144030862041055299)) (node (node (lf 12819095695) (lf 9298077847537477845046) (lf 12819095695) (lf 12819095695)) (lf 100949364644900102929465358) (lf 3326245) (lf 900805693824106524)) (node (node (lf 1062952877763674276) (lf 137998775836694) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056415) (lf 3252619) (lf 9298113863140357341214))) (node (node (node (lf 9597722763) (lf 918834391085056054) (lf 9597722763) (lf 9597722763)) (node (lf 12953559213) (lf 138001863180344) (lf 12953559213) (lf 12953559213)) (lf 6912794663) (lf 918841538447507508)) (node (node (lf 954862087519248516) (lf 1144026467216113740) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 57729259970569) (lf 936826795738136590) (lf 57729259970569) (lf 57729259970569)) (lf 2056435) (lf 9297870667660967264284)) (node (node (lf 1315079680977813508) (lf 954875284074168396) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 794705) (lf 3195205) (lf 94569275572254)) (node (node (lf 3691421747) (lf 137997837041672) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 3441023) (lf 12886327464))))))
set_option maxRecDepth 524288 in
private def p18665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ac5818bf716160b14189854700a62c520f0c1e104c2079a2b0cb0b161e01442a3c2c50302144658b8bd506260174278c48105cd0d0e233834288f30a7c5a5418188f2066c58a82c5162e2c4427882ed05e22c4c01c8181160604ac5d18b0a83030b1458d8b17176a0602278cb1708f22c442f48561162911e658b8b15058a2c3c02d847905da0bc45fd8b1288f32c3c2e98b1d162a0ac458185ed162e2f442e485e70b0a11ec585847305be0eb4162805b019a048c120822f0bb600d458d84dd09e211e45ff83c50802151c07e4479962e2c5423982b1160617b45e885c90bce161416f83ad058a016c58580cd024606942888b0b162e2c5423982b105be0eb4162859b15f211e42628b188bd32c5c22b8b1a8ba72c745888b17162a11cc15882c51636115c10b857f09ba172c2e485e90bce174c2c28c0109d60b7c5898399075a0c5c1e345698af215a25f0c2a502d12ed601a8ba28ac311cc24485c90bce15845fa45ed858a2c5c22984590bd92e5602b80749723001c05a4adb88462e522d1c3d30b460ed22e0cbbf176a12222cdc05917210ea62f7859a874b0ea41d242c7855e0b1a0d1c16f03450bae0b7847517dd0b161628adb1622170458882c505722b6c0968b0b00ce0bac58b848117ab134458c45a38b4617942d64af188ea06822e0c3bb17c10b1656d8b11025e2b6c58a8b11025a2c2c58182c5045a030c57842c5962e0be41d385c116260b145e8457f88ae2f42162c025162e116415785cb0bd215fc162832901862f545784c0596ca2f42601c569086e15e42e34b9b88262e6a600c461073a13aa5ffc03500f117662b484eb0af217625fec15b023d2fd602a8bf497db001c5f64bfb807201d22bac5fb0aea09722f6c5c10bda2c4a23cc47906b20b725fcc2310bc52fde01a807485a70adc1694bf5977e2c725f9c03300e52fc6019807497df08c40d14343856e00fc1a145c1874e17045894bbf82de2efa5f6c15b01652fae158823908f6178c5efcbdf0b0d0d0e1a182d097ab00ec05f8bd515f12fa60a6803b014117062308b1a8b0317a42e08436836f05dc0db452b8a5616025f3c16f00922efe23e8bbe97cb0abc01282c697c7075413a45e382de11fc0d1422d829a00ec200418183022c3c5858b15162208c411685690af2178c58e83b109ba13ca5f0c12d16152f7e2d8856697bb115424443b987720edc1f34bdb89122ea42e44bd982b604825bec06916f92f5e01d8bd5829a2f125e9c239045911ee23d83b105bd093602c80788497092c132824c845b05bc11641a182de0682116c47500a2068a114c18b01ea0496116825f04510486092801102412f462398488979f11ac0cc43a5874a0f9a5e6c29f04892c7e066811e830311cc23a8b1e805305b401481809797033407e4bc981e6089a5e3c29916f108f611e85ff0ae317942b84bc580fe02825e1c07f01652f060bc81cf003d2efe11981a28027004c2284bbd88fe0b7615882dc97770ac402a82de9773156c2eac5cd0ba92ede0bb848308a12ed626385c8971f00445c74bb386020bd44fa4bb1839a07c25d7ca8d0426290a1cfc39f0be216762f2859c8bdb0adc18b803905a514c62f685310b6a10ba5d6c3ef0a092eae15782c49753179c2c24ba78466205a5d2c16d0301141e27b85069747016403a4ba1855e116417d82c48803033407c40ff82760a44082815681f713ec200850e80fb03ec00480fe80f701f4002807a973f010c1674b9d89260c9a5cdc4310a322e662fc85b2972f16dc29ec5e50a792e56153851a9727116c0c042e985720ba25c8c15b023e2e3e00b80b2971b082413a4b8b8402091a5c4c04301f92e1e09e8b868baf0334091451b89fa146a2b9c5cd0ae50b9615c82e48a5714ac2eb4a29945628a41f34601861e172a2acc46b008a0b4208ec15b023a02c600b80b0861f17a42ac42e587760c3c17242e987760c3c174455f819e09d2297c15b0c01050e297855e810b050c0424b8787ce098c0a84b8585720b92173c2b905cd2df615c8b7c96eb0ff41f888ba8a972dd42a54b83896207da5c0c35d0a6a154229cc5390a95141627b85048c0302cc00b811c8b2f18042cb4b7f891a13020dcc4fd0372120c28d4b7d890a0b9a5bdc17703712de60e681f696ef05140b545958b2a2dd62fd85b296d703c4075801e87a30ae417543cd87a20f3412d825516d52da65b4843096e7148428e899c96e317ec2ca4b6f8bd215fa2cfc5fb0b3d2db62a085b48a6b14d42cb45398a7216cc2184b6b8862142c5b4cb450b6916962de85a48a6714cc2d1455d8b0216c42ae4b6784fe2d525b2c57f0bd2172a5b1c48d09552d862b785e50be12d7e0e681f28893110c22484c0887710e421d84c096bb10d42fa4b5b810e125c5aa4b5989f2107425c851296af05e40bd827496ab07340f14b5389f60a34253850e8b7f13dc2df45418bde15025a8c185169f0a140ee4b4d85760af41f34b4b84022d260e6828504e92d1e09c83fd02912d0606c81348b7f0ff428444c78bce1582262c4c50882131a05cc0ab168102de05b800f0171149e29385bf086d18062e78600968b17bc2f64b4189f22d025a1c5fb0a952d0620f813b09720a5428c8159167f180c2a9c5bd0aa517e62fd85f88a8f0a1c1124537850a077a21ac5370a8d10ce1b7841108610f2621a83c90865) (ReplayFast.packedGroup 6 0x319a639c18f03c131c621382a90a3531be079815097f30dac5fc4c6d83a21252635c28b013a078a634c2a104e9319e0b58c65850a03cc04e8150980f126c6034c63831a071a61ec4510366091a613c18d08a1306e13581e48bf708042fd4c17830a071a2f7c2ef0bdd2e6e27c8b9a9627104460b446588ca2c4a2efc2f10bbd2fb60258c3c97430d9c60d4b938836309a5b0c27716c105fe1428ba0805b00b40bf438f856a0e3a0e5c17103950c8615983208a2f108428b45cd85262e4a1d2c27b074911ee1fa8bec858f00bc163404380861732029c05308f5311e2348c4687b301141ec45bf808a16fa5cccbdf173210ca630c375086103c6078815098bf08045e44517852a145a604c27b07fa1504604814898bb0fd4070827b02912f360d28bcc972710645c94c4b87f6312a62dc413085d31661018b9e98af103c1f8842e98ab106c083815698a7105427c8431173616cc2588b43178e02940ac4c51885e313e5cc85168aa30a7c2a84c4d84d6097c0c281de973f07cc0fb807f173d0e961fe814a85a7010c1d282d29897023c0a54c49844603a45e045c38552170a623c03d03b60662578c04915e1311602c85d698871204260455d867612a2018c465006215725d2c0611785004e00a80128abb2eac2ae8ba488cf11645d543098612119a288c3090a2131065b4850a8a230cec2884c3f807a30fa600c065023d14ae2958c00987f11a40ed8194987b0bcc16e4c3b8066028261cc42102b130de1fe827b0a1530d61fe850a861b0c342784167827a04fc0b34c3380960b7a616c48d176d119e2338c2c986311042564c2f88ce0c54616c33b05a130ae09e8c29827e0592613c10702a93096280849307cd308e1f88b609843044408b801e983f074c0fb4c1d856e0aec1a24c1b87da2fe260cc40f0826266a60bc0ab06e2056460ac54b0791026604c81509827152c2174c11870e0d22574cb2d15d20bcc59845858356092a0fcc58507cd07d60fc826703e9303e0d2824a981b06945fac1e703e517c65fa85f098170a542108518981303641134c0787f2142a5c1c0a517052ffe234850e97fb17e45de4bf9863e0cda5fac59d07452fbe0d88bcc977b10745de4bed84f213a428445a58b4a0ed25f5c1850406088a5efc41f052a2ef25edc201044d0b4e23382d297ab06ac122421d84f208742844bcf8bf214625dec4b90a312ed62348196974306141124b9f80c2007a5cec49703c52d8606f8148843b2d8410e45978a32165c1af4b9389de145a2d2c5a50c0515e62bc85f4970b0c9c1f34af9820209222a8c1a503e114ee29d8550824f033c10640b180c22be202fc15b00be02c40934b5380be2ff2278c06309e10b1e1ce82c6969711ac18a82c48b5f01842d7417f842605fa58ec46b16390b3e0da8479036d00fe01f82ce8b9b0c2c2e6402988b600a22c2c0810b092c7602282d2858b00fc16243d1875a0f4258dc21508c6060a24ac32309292c6610082488b8b0eec2e24b178b3a15da58ac05b17ed2c4e01882f1030618045e84b1184020a7c12442e788720b9a587c03700f12c2e1428b54960700dc03a4afb88d6065a1ecc46b03290d3e01b807286930d241ec834e95f307bc2418b7a8b5f07bc2d745fb854209222f7c4730b9617245b78ba917420dac16e45ed885e17a629485b48bcf075422845e586562e822f1c2a304e9178602c8b1e85d7014417545df88e60b7422c8bda8bb7116424445cf88ae12222d8c02b0b610b1e23082c68b9b0e9c16940d78406035a03bc05b00ed171e1f083468b8b01745c245c3884e05822e0c325010916f60c085bd09b62bea2dec0c1030116ee0268af08b37166c5ef85d28b630cb45d045af890606d22d6c4750b81047602f811c8a5f017c29741b982ee06e2162c2b7058916ae02a8bea88f70ac423d457b80aa2fe20b6c16d1725052609c814882b304ec0ac417f82da05fa0c1c16d0305052e09c814a828f04e40a342c9855e0b220abc13b02ad055609d8154833b05bc0ce42df85620b7a0cfc16f033d145627c85148a2f13e428b451389f2144a284c4f70a110b8615882e08a1713dc285451989f214622aac57b0aa915262bd85488b2716f42dd45798b7a164a296c5790a59161e2d885868b23173c2c845898b9e162229dc5cf0a7515be2f2856e8a5317bc294425d8bde09722c7c5ef0b1d15ae2fd856a871f17341c745a98b9a1782190c5df0641072e2ef81ca886f171c21b45998b8a10da2c5c5c3086d0f4e2d783d28aef16b41e9456b8b520f4a294c5ab07a50e3e2cc838e8643162c190425d8aee09720e5c56b0395000e29480028a5b14b400145d380aa178a2dfc175179d117e22f80288b3701545de458585762e722b0c2b7173d0b9603382e485d3019c17440d78282035a270c4ff09c106d60bb81b4864f0aec1934151827a05420ccc1750331065e0ba8196832b05d40ca42cf856e0b3a24ac501092908360bd820c872f0af41cb4161827e0582287c4fb0a1d156613d85be85a30adc1684511856e156219ec40516a50b1619e82d083cf09ac13382468303144458a8181058a079c02c8561009e2be45f680728ac3144458a818100aa2c3c0278af9058a079c02c85610a5e04640d280b68ac30b142888b150302013c57c859b03cd151e26e84ea8a23144416241e7858a2c2c2b0805b1622)) (q (ReplayFast.packedGroup 6 0x170232fc08701b2054232ec11517dd000e001829d112d064e0778193024917fe0bc817703e514560fb8ba503e508fe59f8cc4839711a42554003800614840b1829d114e1e6a084c50117c5036e08a810f003d000e0b58cd7053a000c3fa8299040232ea045c29118e9000e66884b119ae148414e87f5117622f4443871f16ea0a4c13d8ce9017a022c0448ced0f36000c27788b5197e31741e088ae800709ec09c829309ee197c32e86610cc609f414c85150bfa17fc2a08b45181215c40a48c5d0a1607f4135820301b622bc24c825d0452072c64a800303e204240cd823e99d30a7467488ba99a3148414e8ceb017a22f445d888705260a743fa8cd70e3e2dd413d8ced0f36334432f866304fa0a642a08c0918ba09ac10188af03ee08a464a4ced987215342a98b450c06142c2668c0a99d7148414e88bb117a221c674c71f074a0a4c65f4c7b89fe31ea673c03b007a0492453c8bd0172229a0dbc1f703e2120c0db4ce598ee01d204cc407050e0262671c53d026933666488225031a12aa66bc29d10c93356290816899930a8466446c78d8e1b2400f4af988420a545a18af897ab0a845ea4c69840231a2613c0f3179204941028c26992308942348c908263153c29e8130997f14fc2fc8cbe99a317f465fcbbd114d32e62128160996b109408c8160994f0244653801e9963109c5a64ca1839a077a63fc3f718fd165e20e859698ff03840a44be180ae016c0f8429d98fe0a746508cb118fe2f82650cc2b02d6102427d82850a1e32e41358ca1196a0492650c285043e328265cc28504ea075c1124cb198fe23aa650c1db02a1324e222844b0981320e142818f19ad130e24184c298ff148c14e4bfd811e051a372c27b18950b3e641854e853b0b3c372829d18fd2d1e13d8b468dcb1b942924b7b8722324a372c2ab059f2dec5fe86e519621aac353816909fa04fc1678b49034e32840b54cb197fa1492372cbfd02d22dec0e681f116be2ff435386ab050a04fc05780ad0dca13f46448cab032232540ee803b19c51b965fe8b7b16be07340f8898d06e612c4372899f19620a4c5c589529963263420e80a50d4e1aac1428bbd0b2e17f418f8cb113061d6c64380ef01d23252659c295084232e46054bfd996605dc5bd81cd050a2ff465f818516a2069c0ef816519aa027421e844b095132fe5fe852110a61e1c05c8844996b05340ee4bfd96f632cc5fe81630dca32d431081770a423342167c13f09fa32fc23c82cf18fa01942e14bfd96f632cc0b1813f02ee1b942908bfd0c9a330a663c2f115c932ce66c8b7b196614845c58cc710a5316614a8c58998f1e1c40d829118b132ce66c8cb2996309ec6584cb396f607340f8815b196608041224cb38dca058c2908bfd9036214c14988450e122ff46724c7780b231da650c26b04063282115c27b04550de61bc8336989309ec1fe8cb296f723ac1428ce7100a06146748b7b040206ac111816519ba05340748b510ce22f025bdc185038e06140bb828500b6331c5bd844502ca33545a8826b189133a63728805196a058c3984ce799b2201265ac17f07fa09ec1358c4d16a2125c65a4ce587fa09ec142853f0bd62d1c1d2850b01b2021c113849704d6078a671c285024a089c0c78c8a99c309ac0ee4cc7830a0a1401a8033198d31962018c64872f0e5c1f3410d88360a542e6810d1971337e10f8274886b17d421a8c5c99bb0a140c780ef0445335604b8cd499b701640914cd78066077262cc1cd03e22d7c05284b1167e30e2372c85118b21ba43728915030a336466b81c699b306140df4cd7839a2d44019818500b6059466ac285029a0244645822299432d440488ca098b306140e3899d0536148437486e518b22452669c20102fd33460c281c718b307345a88033039a2d440c2828503be04fc0df81a916fe2e7c62c8cab195a074427f8450999f00d40924b3f967e302a5eac11517a932261538c88999b0a945a44ccb812e0772664c1190491331e5a8826b044531be2018c6e998b108407f432f87f20cbc2854cc3840232b423c84ff198508ae5a380d904552ee65dc84ea8373109c15481b88faf2ef43eb4cc3840211e414f85011879322625f84bd19113306250850e997f12fc6384cbd854e109c5a68451192a12fc0fd41b9837231c265dc1a5048d3166132826b18b132e659f815695f32be40ab4cb782f6322a5c1cc0b170630e265ac0871967142c5ae83a499632d142a083fd074a142c0438497161532be13580871739074628081d104e932b614281910449321e04e8c86995705041018b4899470ff413d8ca3029132560578c94995306140e1409981de0262653c1bf00b6071a652c0610169328e5ae85589943025c00f41f9829e02740fc41b580ca06d264fc0e901de007a64ec3d502a1326e13581f297930a1c5e44507892e141a64cc28504d6087c0ee41b9816206e4032816084e309ac13082710bcd325e135826104493256056801e99270814270452b8a560b1a648c225044e01040ca4c8f8cbe198c2284c8d869a0c541a54c8b8406007a644c28516922d5c1028450990f101c0a84c85987e08aa641c53d026d07d60d380af03e932060f98c7d03ed31fe15481688bcf2d5c2f3827498fb01840db4c7b840a09d260dcc1b045531e600b812298ef015c2e14c758156107c0ac4c6787fe) (ReplayFast.packedGroup 6 0x2a4a08ecaa105e22a52017c001005e06ec53a8a8714a608c41348273006e00041768053154609bc122857b172a07c41ef81610f46159c2c3847f00aa13f447084fb11be237408383ef17320b82029c00100ba0bb4581404d800200be1768d248003000419d84c7150e06ec53a802f144a0134028cbbf157d00be0dd80010676131c5438a75005e0c34529402f80a208c40ce40018676131c000802f08ea014c5258a5b0466067a029c47500a20682017c1bb00020cec5d48a49005e29bc0298a7c805f00dc02e831300e900060dd83090b962dbc000846d08ea04746b740018676131c00081a1000206ec19d8ba904d209bc23e8a6f05be0eb412381bb188a28cc18485cb16de00dc63c8d25062e0c645368a73005e16c42f28467141229dc19481db0145047613782690376091c1e88a6d14f60b1c51983bb1889013e27e84c0800306ec19d84c7000204742cd8a6f009e286a2cdc5bb00aa288208ec26f04d20472000c001061b09bc13481bb023b091c2974001800206ec19d84c7006e04742dd8a2d0466287208ec4db14e60c445d1400184de09a40dd824700020cec2638273023a07c40cf88d514360c440608a72823b0ae413782690376091c19d83090b962dbc263850104e613fc0ba819f023a07cc24084f1061a11441888a6d08d229cc2f28a7688fb0c4c2e2433b8b9206ec01b826904de0c245438a7506762a8c02a847d0b5608cc5df824714a6166c2b3858717760eb4090815b144a0d4c5578319174511f60dd85c906122afa1e8c50109fe05d415b846b08a10cee55f81bb150e09a4137824706762af426e8a75046611f402e819f0aca16a41e884f2867729d4119827304d212040f9831311a90c2601b850109fe05d419d82b90bb611ac228848109ae134426d8ac106122aca2edc2b90a0213fc0ba8d7308a211b424085db1aef134454d4d7589a22b026b9c4691ae211d426b8a769ae3135c2e78ac286770cec6b785cf1552173c6b38a9c9adf11cc23a8a6e867700dc28084ff02ea0adc235845108da135c2e7831705a22b0c19d84db156935b62688aa685e72a8c54b82f313f135ae22c8457153935a61ba849b1881359e22c82f117a1049e10f81269acb11d42444d63842e14aa2e3c3ff0b8e0eaa676c26b19d93586070852d18fd322627e8c889a2310541f78d109abf09fc5ad4d5d96da315a5ddc47f1775313e2098c4e97c700445f14cf7828e2db42164291820a0a4469a4c1b850a061460d43f78b6a15045a283a5186e021c1fb4c5f83fe33da2f8c47b09d217c25fec3fb17f9308e1438c5e872b09dc611420b84160e526adc0230301314e14a8c52973f17fc5cf4c4187de3102684c1411a112f3e2098bcf085d35661f783f10c49355e2a08c5c9aab019458f4d538a820e94043828503c609ac6044acd817e02f40608acc959703240638aca9aa3003c002809e9a6f34dc2184d4f890a11426a6caf90bd5143e144850e989f313c2184bcf979e16ca6a5c0170012028a6a3c1751a8d3526204850e990309ac1008c8081db080c076822698df0a1c637413780da04da634c13f18d1351e0bc81de98a3104c6284397840609bc10283969a8b0a1c65b8227044a05d464f4d43880e0d1229cc4150a7205526a0c3ef07e21c2a609c4151826055214ec29d014134fe1f783f107da1d9269ec3ef07e20fac3b74d3b8a82052a69cc05d161d34de2a581569a6b105460981568bc713f410085e29a670fbc1f687d29a630fbc1f689849a5f0a1c09e8c8b96ae322c13a4d118862152c0ac49b387de0fb41f589b2860701b41be830298f3003c63c4c3584f615045a283a5186a021c6884d2d87f62d82665c1871995338e0038ce2990f0a2c64340f188060a2c04b80f09a03037c6804ceb853e33aa098c13102ad34ae02081dc9a5311ec4de4d27840e2f32692c0371745348e148829512e534861de83c69a3f025c0a84d0f830e343a68ec28d04e9020e0418d129a370c8c689c3ff069a344c1a54d1983ba123468bc4690951345600b80110169344e16583869a23125c0f04c7584ee037c63a8b6099af09ec66b4d0f8136077226fc4df07260832674c29904fe33a2686c1a5053e3162685c1a5053e2d7a1cac39509c1342627f820b04e9341e223844d0981341600b800901412e0e5a185f91705087627483f501c60872681c25104353406071876c99ff09e460340e781ce2d7423d4cfd863e0dac1af4cf999f2245a67dc1870136078267cc4b9120933de08580e499eb081c1244cf386e60d6a678c0ab1725338e00280b4996b0a8465a4bf5853e069467185530c06302c2588bf499c70a54210871f02ae02940808ce30aa133be23d89ce99c709ac5e6452d99c6150a11ec1a503ce303c0ad855081cb0a4c277823d0b99037606e80e50a5933b612081f099d72d0c2fc8af904d62e0a674c1cd16b617f42a68b8287ef125c1a4414987fa2d82073c27707ee039c0a44b5b84f60ff42a08b4516b52e0e14a8b8299af1b94668cb5d180d2d6e1d28b5b0a1532fe1498bbc95f7011457d4c758a8615bc10d4c3980120044039429d807a00ec1114003853a000c44b4bef890613025f1c00501f12e96200822696eb089c02082248007148c0014b3f8036003404f48bb88420a540ab48a7851203ea38fc295187119861ff834d07c20eaa049c1d30126))) (q (q (ReplayFast.packedGroup 6 0x9bc1f18469044e28fc52183ab065620f442084e9101d009601b800100e5004e009831900ee068c22b8069008a13d44f18a9f151e28046b385cb0b922dbc5d480248027004c0d1c069157d01de55e8d6b00d2011400084f503f6172c2e48b6f098e2ea454689e1153a00944ff81a314b215ec03b8a7a804b11cc0128be5025a30cc5f68bab071a105c18f83f30b4507ee2398045091101a60fd80690027004c1b28045000213f427d8839106e20d41f784131736095426b8c4083f701a4009804500022aec543826904de0b1c53a8247174d01a6009800104d213ec1378319078a01a455d8abd13f22a1c1638a75048e2f9c1198565103a20642b984e904a501a627e8319002614040fd806917de2a6a034c50109fa2fbc0228ac513fa009419d806908cd07ee6b583c30632004c022823503f60bac545805514f108d6536805514fd07ee1378269048e09cc0fd89eb14d604b45248bd903e107ee02a89ed15e2131c2e48d6680ab01542d641a3806e0c64126401389a2004a03bc037063201da009c4b105aa004c243804500022a1c1d18041048a30fc50880bd144a01840fd80c313f1004e0d1817509fe1404228801309a2000400681fb13f2133455c8c3f05a107ee18c8078834711a426684d1157101a61948384809b00041f283db068e30fc1a24045834601a402682f313f22a8c17b8045155d00be01789f505e227c20d1c04d00d205bc0d189f505e201144f841a3809a01a40b782ff05f20114549416f976627dc17c8aa080d30bb4033c00100f5017e5518a9705de2aba026c2ed009a017c0008d38809b01340338a97000208d41ec4067809a0bb4180806705aa00040ba806908d62bec1e88b1d061a083c240839902de13445598ac7158a137427585d1098e067e5e982e514ad05be0cf84cb14f101a60ce8d7680cf0b541848d6a80bf01344f883d1090227f417689f9099e27dc00083d908d609cc1318511058a078a026c2b90a0209cc27f826909fa09bc0ba82af009a116417f805f061a1144236848100d2011c033806300ba0b8c4f4824f03f627ac50089fd047205bc46d88d911c2068c25d84ed180501a602682ff02ea017c18682ed05f601a44f584ff0a020ae42288481140227dc000826904de0b944f4824f047208c6139826903e61ff2034c001161d017e02682ff05da11a422c82af05ce011c033806900ba27a44f589fb13fe11d40ce89fd091628040b784dd047210dc2b481a2809b000402689f905da34e2026c2fd05da0e1c557400180be00041188aa30a0213f42688bef154d00060ba8231061a11a4242850109fa11f4118800105c205d41868469090a0ba40268a8685d30ba4264caaf08ff135c558447d89ae13442608ac088ab136c55143a3957a2a5c55f8a3d066f13746b1430d8a0213fc15c8d4e85c3136426d805f046213fc5518ab909a60ae42348c2d1575000602f82310002140427f817513f227d415c848508a211a426b89fa80bf000402f823113f2140427e84d117de27f2022c26304de0c5402242dd85ba2c72022c04516390b761d38226808b0e9c113804480bf017c54380c3017e04bc0968a11144a28f4529815b05c10b1e28084fd17dd017e118850109fe11cc17c82c7056e11ac5db805f0a0213ec5ee84db09a22acc2ae8ac080bf0c3411882c707a206bc0d681a90a0213fc23582b7176e0be423985c9175230cc1d6833705f211cc02585c917520b7461983ad06a20d4c0968a2b00be295a19bc12f025a030c05f833707462d2c52843a398f2048c05a80cd14310cde50285d7140d0c3611882c70a0213fc23582b7176e134454542c7858e2a3416382f908e6012c27a8337004a27840978d670bbe172c2e48b6f17520c342338c3307e60e341d1831f082e2c5a1ddcd6706832d941864337953a0b1e17c8473009608c416385cf0b922ea461982dd075a29fc28084fd025e04b451b8a4d00ca033458f812316a608f40d68a1f09920d6454d42c786760be4239804b004a0c3423382c707360ca42bf85c9175230cc16e85ef066e28d406180bf14162f5c50e4337825a0e64061833713ba277c11689da866f0c7c20b83f309ea15ac2c684d7066d0cee22b82f918090c3622c82ff17c90b7e2688ab2808b16fc022827304c60b7a184c45508ae2b0c55a851115510bae27e84c485c305340b242df969630bc0f142d18186284211ac3d109022aec11a8a1103b609162668ab8846b0f442408abb04e6098c04381e30a22134c5574231800207120ddc12f148106861988baa833f29cc5368a6f0a2229da0cec50100a713f4621404d825a294a017c2f905fe2a4a000c04d005e000417681bb0a020f7c27d83e300a635bc1de819d023a067c0d08a8114de293c54982eb08b2158c5b784d7154a11a425483410652283401582c907320f1a0d0c2f1149a29b453f82eb04620ec42b285a909e6137454e419f95560bc454f419d87be0f8c1de803704c609bc2358b1d05a20e641d382270332321c0ce8a8f14b604ac522419d84c609bc1138269048a06745358a4b150228d411c83b11236037c3a7419d9ade06745248a6f146629ec11a83b1042e246a0cec233033a29645178a4f08ae085c26e85d90ba5067617585650b5206741d8812b1471067611984fb025625b448d84f309c6290a021c46b0085047608e82f505f6) (ReplayFast.packedGroup 6 0x3760708cf6818f126c32b40a980261ac203cc299176101de00986e880a70cc432b40278c1e009c314841307d210bc2d985f9197e186a013c5210c29004e00982b9018e009c17e82ef05f606845734027818e02a403c80270152004c17682b9002a0adc0298bf115d2017617f8cc680a702a4009801d002a003415b801b00a60b043638349092e01da029c0a904f6017466880a90dca0172013c2b7079216d42a08b45049e2d1c1d28559186e009c0438461092e0d2402985830286117c0c081490cfe061432b40c78152004c17682b9056e037459480c715c20be459640dd80260bb415c82b701ba2cac18080c715bd037600982f505ee0bb415b80c715c501e600982ed002a003403c80a90026037415c82b7033e2b8457282f115d1067e15c819f05de0bec573419f85720adc56f82f515c50376054801305720adc32680dd0b6a0f2417e82f706022caa06ec2b70a822d1406e83a5186e021c24b83490c91037600982b9056e067c1278b2905f22ba2054c0dd01521932062c0c5168d068617680c6815302a406e86dd0342068c5a385490bee09ec0a2801d002a003415b82bd0036083c07b83ab07fe301c36341a181ba03642258445087a113c06f8685024a061464740dd86ca02a406e83c90b6a15041d28087168a30dc24b8b4701b20adc330865b168a30dc24b823481bb004c1768382818f0054006807481530d94054806984620f22009c01300d21b74054c0e703450226055871e80ef10d461b4069878a01a2009c0c700d20ff40d0824d048a08b406382ad056e16cc2da8b710a822d1403b8b47074a156461b80d9010e004c24b857d0b06198430286cd09320224208865b0152138c11c40a988c214ac29380dd096e02a416d8360849b08b412685b5049f15045a283a5066230da126c0c700d20ff40d04245818e0f2411680690b6a01dc1e286c48343068421842358a820ff45b08d530d0108b60348235018e09ec1fe8145003a00341e2822d079203e40d085b51882150432d8497074a2d8404382398d02306c3254235818e01a41fe80e70346068421882319aae16d20d0c40f08220f0c36840c780d209ec1fe80c7034208b61e183c50dc61b741c68c7f01c207ee2a1859d074106861fe81fb033e06820fdc3fd03f606862da83c3034107ee1b28230818f01a4063836503f601741fe822d0b6a08c65a28c37056e15041d28087092e0d241b886c2845b10bc0d08411077e1b3202ec6dd0d920ffc02e41fb80d20ff407380770b6a0f0c0d181a1834210ba0d1c0030d090686208840f0da1067e13d8541168a0cbc1d2419d86de0dd436140c7865a0cac62440c596ba30da03bc541168a2d1c1ce855880d301a435b807704f60ff4360842f0b6a1504625406980d201de36084110d7501a603483fd056e1b041fb842e80d31b041b2827b056e0f242da8541168a2d1c1d28c3701b2021c24b866118fe1af202ec2bb056e30741a38497010e3122029c39d059101360c08d5b16350116246849103ed010e21c8c308027117403b40018002004c57d826304de010c18a82dc80870134557804d156a115c0268a8500260f440008afb008a098c137822700862a842688ab3090629cc02a8ab6809b136c26c8001157230fc0638a10805728041198230804b0d4c1a88a2a8027004c064802a80270094015801308a9012e1aa8a20804b009402e8069009614040298ac0809700ac1b2804d009501a6267802a80bb009415c802b06ca0134000850104e613fc134817515722a5c61f846914220c34228832d090207cc40140258056009426a89f8804b0174012402b818a004c55180c5033a2aec03484cd0055031603484d70057004c0628a93154a2a8c6b68001187e28340158aa308b20114025832908ce2dbc2e580bd144216bc6b28a6e818b00040628ab9187e2844061819f13f1031628084fd188603120cfc3111a7103160228175018a35d4234830d0bb503162e484c702ea13445608469061a29e40cf8ac680d3140427d804d018a01a2039c05b00e5019e280827304d213f426084c5090607c2023c32d0d85004e0098047009a140427d80671a2e2a62033c013008e2a5426a8a96808f019c02380d90026013400083db09f60f8c1d581a309aa2ad41ce81a083472abc55e832b073a20f2033c013009a140427d806700d3345c55840678026013426d804b1571011e009804d008a000402381a300ce0cb40fd4067834600040238013009a01141168235073201a41e2806680d301a44fd83bb157101a60228001187e27940348a10846b00045618c3f142d08b619581fa8347004c5578013009a068a0fdc3c51059068e025847e80d30d042bf40478026011c03489f70346030c50741a38002004c61f84c8818b135c5574069808e01a4009804d01890686425849b107903160258001008201145578ab1156a11842398d710b962dbc03b8a0f00e6003c5f4407780560682025c50109f6345a023c06900ee0cb41958001008a011c41882c300ce031450889e5009617bc6b340c5800230fc54489fb025a08b452a40478002010400982d50636011c61c80f8808f0cb4000804100e6011c02b814d1422280c1a985de80ef004c0268001107e0dc441d40698026013451d8069002628ec000826304de089c0cb8037007a279c0628a0480d3000413183db09f6)) (q (ReplayFast.packedGroup 6 0xa400081bf070e014c03d816f09e200ac18082de805700040df826f04d2091c01589ec80a729cc180807b13d50136011802904e609a40f88001037e09bc1318225048e013402f8a6b14ba014c53d405f800209bc131822509f613f402f8a8f046e2024403880507de13445e7405f800208cc5348ac900a708543fd404d800209bc131822509f613f4405881d103e206c13c84d7005d01260148001037e20d427e8029107213ec41b800104c609a413783ef082610bc2d985b50bf22d1412388170b9a20cc1e08225009100be1f7841300a500a60008029038e00bc0268800805300bc026802300ce016c5be800109a22a9c532845b17e22f4450a85cb061e00a2017c02f00b62df41c3805e80cf140427e84c2805f01345be8001038e00bc000826f04c608941ef83e30ff601dc016405f97f6017a028c3f50be10136028804d0b5e019a03bc3a717120f1c06683bc809b008c1f183db07be0f945be827304d207dc030811d00ee01441c380c7000205bc4178489106a172c1b8830f150a27dc0268ab480a32df4000827307ca0f7c13483db07c6069c0e3805103ee04765fb8bf100ea2e1c01c81650756056c6904051801a13fc280817703520144228407788e211bc563405189fa10ea024c80d08f620c2016c001005a297c5338217146100b65d78215043228d2011c00104c609bc5438023009206fc02d805100ee088c5f88a3d0002298413983e504c60f7c1ed84fb09fa0f8c0ee8b87005a21e443d87110ab603841fe85d510ee2afc209842f0b6a2d142ac84630a8d01de011800100922c540df40518046000402481bf00b62984543821317ee28f2024c07b004700045308a8704c609bc4fc81c70046089455e8215163620342ab84c7009201445be802e80a301dc3f7404993f22a1c53a804900a1031e000845b08ae299a02fc11d00bd01de000827304c607741a182e4804f0194124401d84d60984111401b801a11a4616401384022be2006c077001a009c35a841306fe0f242d985f90036004c28c401b801a009c35a866b05d20bcc3238d0b0ca900561bf83c88027003435a84b90d390036006801d05d2005400d80c7002502a614a8c1518a9004e03b800d0a4602a41f78674801b01dc013800d06fe01da006c00d02c6148c11c400d803a058c03b841304fe0ba421e800d0a4635641708431178e07342d985b5014a056c2fc8b710a820b245de8cbf09720d7c00986250c1e0f346078b11092e0bb2009c013072a1a3c58886868153007403b82e9002a006c1bf80b3058a10c45e385b3168602a415b862f086216cc5a182b9057a14e40808b930cde108c1de42b785f219b20ddc2971631067614c8b5e818f02cc5e340a9803a0ba400a801b01662f1c33b866d011218ba051c41318c10076291801d0cca004c304402584aa2ef200ec077004a007401380a305820e1c0b183c30851028e1c28024808f0a5462a4025804a112c21e82bb056e02a46a1852309550096225843d004a12b405184cd008d028e174804b96761344599404785d20adc597800d0036195c19880a315e500960ce8076803b007401283db09f6112c21e8015003612ac059816305d5009622584fb087a12bc00082b9056e031c5528a6315322ae45448ac3042a119200ec2b9003a011c55282b905d22a9c2658aa2803b0f7c15d82e907b613ec225843d057a007451484ab144e132c512401d8cb200041748359004a098c137801d001a0e1c18c89fd151608941e280fd0375011e27d844b087a12aa012c2e9057200945598aa1008e288c1ac8658808f011c15b83db05760d1c00a801b009500961ed82b70576011c1a3801500361964012804b85ea2cfa012c2e9004a012a029c5310a15011e17482b909f601dc225843d001a0adc00d84af0146014c5528ac115322ac45098351008d014e006801b01460adc32c8371152a014c50742e584e60b92025c2e905722a9c0258aa085f302ac31742f787ea0e3407185f085eb058c05942f1964a2c841788b2285e70a4c34642ef85262e6a116c22d07290bb60cb81de818f031c33242eb801a0aec15b801b013e0d32174cc93004e01da173cd3b0b690b9600081de828f0364043814685b70954603402f805e0bca11cc6f1002618a20d1c00104e6098c0ef40a9889610f415d82b7167e0d1c1a484050955009e2908cd50346109c27e82b9001a0af411c86a507860ef428e8695023202a41bd802705822e8c1c482da84733354207816b0346109c27e844b087a08e4160814f0d621a642548d690caa09e433e8b0b0cd50b8630680130ce90b6e15c82b705b62ba417882dd85f22b8216dc2b9056e2ca402e8b3085ab10b42c885b885a3041c69a41a3827e068a164c61b00261b62163c5350b7210b2162c411082a18e2161cb6d07290b0609e840716990ab61ff83aa8547042c6b041a389fa32c203bc07705461ba413c81a285470a8c35540778cc6068c10780770c4204f421e801d001a113c14586ab0a42148c37686e902c60aac31f8671039a2e0c2f58c070d9202740ee8001032e09d4686820c854701dc310851f0dda1b5405c81630c7d01de03b8b7684a70a3c0a8424f84fa2f6a126c289044d091610082a3049101de2918076847313ec09e8409169908d60c28124845b2db41e441a1814a05520cfc5b5168a11ea0a1c2a31715) (ReplayFast.packedGroup 6 0x1bac20783f5056a0ac41aa82df0d1216cc2cf83b30202042c2fd869086bf0fd415a82b106be18f4207835505be18c42d9859f0766040408582450c650d7e0b1835e86c3000c341435f87ea0d5433d8003081e0af415a82b10b66167c1d9810102160914345435d856a0ac415986e70dde190420782bd0b662dc42cf83b30202170c63880a509620d8c36b43458a3a190c0b186b285cb0ad4159813b0836041c19d82e50b4e14cc2aa834502ae096c2bb83eb0dd61aa428f86e686b319040ac86d686ab0abc15a847b09d20e7a0acc0ab02b10d4e1008cc886a30da42cb41fb87fa0abc15a80e103f631721a6c41d05620acc25c8cf282b30ac4159841f170205621a2c421052a0d1462a434385620acc1b5835c85cb106c09d82b505660b941a143458a9e14cc19d43438b420cea1a0c49b186d0cee15a82b1020e0eca19cc14d1a5603f2198c23302c10cbe64288a6865b100c02983aa8657273c4ec877b01ce252215bc2b70ded0c6e17c8b6d1a59028e1fc80a2862b09ec620405188f601442fa83cf0b260af20f7c1ef00fe3292188c413082a1f8217cc3ed01450866001892e830708645dc81828017002c17c414b8016052a162c00b05890986005826081b7002c06d4239801608e20bcc00b02f108ce0058232819b002c066417b801605ea033c00b00cd017e005805e80a7002c029402b801600aa00fc00b003d0c361f7843286130fbc5b4847a84bb07fc12e4301850a178a17fc2a500310bee635849718810be605780ad003e036c69342f5838a00dc0df42ed8b9e180458d42438486090413a42eb851e3522164c009000a048a15bc6ff08f61bf2153cd5d0729075e00081d6850704fc666405d85f60172139c26519d909b61288c5e846f0024164421f852e2e2a10ec4051981028613380a083f30ce415b41f7893e31b20cec001148d05ee09f8cbc82f3025c11b4177827a07e2033c29f00cd05d61368396823b099464040a184e60472027c52302d1002e10f817902f6002c0278c2b01420aac00c40a184fe351c0bc817503ba0874339817902ea09fc0ee80871a8e125c624860a809f002c333401989f63472005c21f02f205d400c81450016013c3568c350b6a02842a485f7186e125c29b867901ce1a7c1e086a718ae1a8a050c3fd02f205d41d28b61010e2d3c33c404f82ee067405084fd1a0d002e27d80a10015006600c821f089a111c0bb81f7033a013c05041f7843e113421f817902ea07dc308421d813a113421f84a883ef0a2c6a381dd013a12a20b3c2a704e9028614c821c803313ec10f828d00322d5c10e816680330aac0b482a50ccd002e0058019050619440fb80a0850705e40ba82830ca20a340ee428382f205d414181dd043d0b9e06f82ea84df01b41824253882a03fa11fc40904a5087e0bb817505d908760bc817b04fe0bd20fbc4a7051a351a0c8c1ff0439063e20a8421083e27220a5c29f039a07dc09e828b04ea081c104801b0122025c00f40c3959a2b2c56880c315dd04b60478722818f30ac13782991956073413e8b57169211e40c7808700060bfc29b8c4d032200f406384b1044604b404e8095067a09a41bf814b043e1c3410f823f07de1dac05c86fe847f0bbc62986f8843f0fc410f8413173610c412a82e6843f0fc411f85b5043e357c4ba423f8862105421987da843f16cc2da8b431abe1fb404589ca82970a640e684b1046607c40328161081a087c1f884310b6a15046af814b04aa2e6c42a421f9a821c14177870c825b09bc14c81cd05fe14dc0c8818f195600f4063822309622d24626800308f20c04096836f06ea256c3e6823f135d04b60e6826f08f2063c14c8b4905fe313429b803d043e0be41c28091001a2f8409580650a5e01e2095c12b15ae2c340978b00825704ac569812d160904ae095812915b90c0614c816305f10bfe0c7821f05fb076c092407783ee01dc0f842f9978a003c0db418f84de11e40e68b5105320be40db82ff18fa1104585827d03ba11a45ab818f195608cc10f82fc85ff0a6413e81cd16a2077417c818f04de11e40db8b57161632ac119819d091a0bfa17cc27d039a07740c7829904de2c2c63d8b5719560be400d848d04660bfe13e821f161607340ee846905fb0bf4254850d02a2059217ecc8702c90be65e380610339087e0e6826f04fa0a6410f8c9905eb30ac13a421f84de0a640e6827d029a0bd429b821f185209d217ac2f50532073401d826f1956031c290843a85eb0a641378c2b039a09f463d8b57007632ac063848d029a012403c823302c909be13e826f00020892179c1f70bfe08ca176c1bf0c89003e007800501410bae2968b4685d3129c63542e589ee0fd429442e186fa0f2216fc40f05790b2600b80110019076620983eb0a6211ea00dc1cd03e22d5400d81dc83af075c0ec8274858b110410084430872019a160cd1104aa310215ec3eb085d0aee1c6840f07650ae620a8d36856f123c0408326801b00346a24271801a32da134c00d1915098e0068d2e84c3003464f40db801a036a11cc00d184d08de0068ca68467003464a4223801a32220b7c00d0bcd04760068270819b003466140c7801a2e7a03bc00d1859019e0068c3c80bf00346104053801a2daa026c00d178101260068bb680570034228401f801a007a014c3a71711008e02680490046)))) (q (q (q (ReplayFast.packedGroup 6 0x621acc1270a460aca1aac13d04c232640e7801883f707ec0f84345812e007a1a1c5c30647024c06d42b38566225209ac0e302690ace4cb816b0646266c60c88e9104a049c0ac898105f216cc2fc8b7113020d0c4a882b313150d0e65f898a8667128c24e802a864b06141008c69003a2f5466e81cf01d2007a191c51d024d0836224820c81471b945b680a28617126c450430189fe2e32029c0530b150b6e02985808583014c2cc4203839e036a0bdc49b06f105d624d83f917f216342c885f90be60b6c5de40cb8a76032a093c203132e0c4c18582030582262c208837111d222540e6830d0b6616d42fc858f168a0d144cd8127125209e41a1412788220fbc27b81271302126c6b4831f174214141998257010e15ac637839b1321049e15284fd19560734145813f18f60c0413a8427013a321c2038c650132049c0ba823303ca0c9419185c3094a09a4032817a868b07342088bbd04aa0d0e6208d69092e31ac4c0433581320a1c1008bdb0cba08dc130823301250c4e10189988617080c0b54123995611e409142038406274c160830b06260a6c09f83fd04f6000c45a894104fe07345b085490bee142c24b8b550346077c01e827502fa07f463a8251109a25ac00585508627058c3b9430b921e080e290834306260b040b1837f040609fc1858b5b0b6a0cd2185c0c7039a09fc1f7829b027e1ddc3b4873f082612e413c8d6918820bbc3b184970e9e2d540d18095013609d406d82070616092a101c3ef05361c7445c837f19ae104c19a806911420c542da88ad092e15041ca83a5168e21d404380d904fa093c3308227110a0b34135820305de12c417943438a420c4c160834302c60d121a6c2791ad10d161bf83ef068a1ddc4a282c306690d1620984310b6a1504397839511950d0e1bf816304fa1cbc43183350b6a0cee2a08b4518120e946578c36866b0fbc186843108262712189c521058224440b1837f13ae104c45b877507e210c42da8541072a031c4a142c1858205a2185c1b1003d0bee5ad85b485cb080460442c7813a2d9a160c2c1058e14844ea42c1858e059418982e50616148420a83ef06fe10c445c85b3168603fc4b7884f039a0dfc20a8551018e02944a282c104f2126c17d89b686270b1c2908912861714843f342e58a42275a163c2c70fc602e44e042c785ca059418981cd05320b1c19a8b830b660c2a19ac1cd08260c2c1bf85b5168a0cd413c80c70f750cd660382fb0f9d0c4e48887ad061616cc5a1808912050c2e1f78c5a85cb22d4163879907de218c209837f086216cc5a18cc519d62212163c7e50172270a15ac1bb1aaa087a159c1cd1a16154425880a519f90ac612081fb81a207ea157c0d100f209cc0fdc065024505660e682e881f7054c0b2405380a62ddc290815900a6148c07d82c703f61b7a0acc52301f6056402983f1056a0acc27b81390bda0e6415782b106fe0f242dc858906060564208840f05ca1b3a07dc0fb058f056402983f1056a0acc27c8139082617b20acc6a900a605641fe834482b30acc15a83350dd613e40298139058e15ac29f805300060562163c33506861baa0accb610d0504a6212805f02c103ee19d86ee80a703ec029812907de0ad420982b309f217b412b802f04b213345e7412982b2148c163815901f6014c0b18641052a04a20acc0fb00a60dfc1e485b316e20d3434d405381f60b1c02986e1061605a4185863d02b21b6c18980e306c10566185863d052a0efc36986bf06da0562189c421027613e418983458a461b9a189c2b505660fd458b8312868710743694313855e0ad41fa83a085cb1b2c1df86b881f70b94189833b01f60cd629086a881f714841f784f7056a0acc07d83350c6903ee29083ef18e212c407d869a8677148435740fb88220dbc07d4313858e0b9418986ee866b04ec20a85ec86271acc37583ef09ee0ad415981630c860c4c09d84150bd1035e1c9811101d2035a189c0150dd50b96291851d0d650b1e30c861f05ca0dc4163834c85cb189c16ac52102d50b1e2ca83c882531b5c1b8835881f70ac415982c706b5014e09482e5081e014c30e86130a46188c1f7842f055e0ac42dc8589078a0c0c30b405382520b9418980530216103c16a83350d4203ec35783ef055e0ac421785b90b120c0c1e2869281f71a5c350828f01f6129c3294335881e0fb421785b316e20ac4159868b05420ddc329869b06860d6c052866909622de216ac12905ca0c4c0b480538216041c080840f055e0acc14081630c7618cc20182d502a20cec31b83ed06ee10bc2da83350c5a163c02981cf173a0cca19dc40305020b540a88297066a014c192862b0492303c05b826b01090b56207808705aa18dc04e862c866b161431542d5855e0acc1f6837705a90c4e17282b1056a103c1d985330b6e0052172c61f05ca0c2c31e42e588360cec2d38555172602ac369412985ca04a431e861f0617058c3544129868a10641cc83ad055e0ac41f5833506162a441e38313025227ba185c399075a0f1c1a2833507d61064158830b025310bc15782b5056216cc2da859f07520ecc09483a086170c2c18b89f2866b0fac20c84f9056a0acc2f642d585aa0cd21a2c2e5056a0ac415983450c3e189c303840f05be16cc6388b710b3e12c41d981010b8602941b18618868b0d141ae835f0c86) (ReplayFast.packedGroup 6 0x52a01cc1cd04fe00e2059c1b100f102061f880dc80f71f54148896080c32bf405f8adc807f26ec696894a80732d9c10481de8043005c0048d150251001e059803f0a420f041e18007018e01f40b28c2b004201ec1c3837f0072056c0954039996a05d2010c299039a0f0c13f802117c201d45f8818702b9008613f83c300460a640e68c2b04ea031c0b2823d09be109429081c516fa0ef41888111041a2f1a003c0b302ca02cc01f83c10786001c1c3837f004201ec1718d1519c60c4416e4021807e0f041e180b3000e0dfc1c3802100723454188805701f206ba01cc29b084a05845d182e2804300fc1e083c30166148c69e800706fe0f242db853d0b6a2d141c3829b084a09fc002802119c6026c67d818706620584171818305fa0c2424b818116fa0404035803908da03bc0b6845b061e172c24482f10266084c4678c370a0a1c94274872c800f0f0c05983c107120dfc0038d1519c603e40ad806100f604aa030cce3035e015e03080570389001e01f8521098a148c1e080b308160f0c1bf83890536109409f802302c20ee40408007064e123c0254081884a058408b8075025202040614331830e06fa188c15b02c90a7613581cf0539006e0e6815d003617040c38d09003d012e02584cd09ae2cd2184c1e103ba0994135836a85ff05042af42e38186026c04a8165055604a2059c03f0a4602ca0bac29904fe2f1c03c8175089210ec084804883ef02fc57b4175853207340db8bc700220832059c03f0a4202cc0638b7b098a05d40b1809d190e02640fb80b701d232640b38cad00560f0c1c380c305c6016c243417586fe02cc1e089b3007e031c29081630622021c0ba830905fe04040dd4311807e058c05980c7070a02dc17e80c3078601ea17ec185192e2d42175c1e308d20772059c13d007e09fc059809d190e0aac17581cd16ce07740eb80cf07820ce2175c0b3007e058c643809d078202dc1af818387862fdc1c380c282370c0413240b385fa0bac1e080b2816b06c408d824a81670e141bf803f016a0a640e6827f06622e3c19c80b317c2046c09540b3839a02cc5e1800703ba078c5da84690952123460640b593660dfc01f8299039a148405a84b10306105421885b316862dc45c180ff12ce25840558cfc830726cc1888182816b0a640e6827f178e14542978b8f016a0ce464e4331839a04f413f8299060215445e38079003606c40a6834517e6044c095431188262e6c17782550f8635a43e342fd87820bf2184c415086216cc5a18539117602ac48442ff882a10c42d98b4301fe23845cc88d885a71ecc3d887a105a61e9a17ec03f0a420bac17e89b305fe0c245cc890700a2231a184c8ff1212246418488d085ff1ec402887a082eb1ecc3d887a702ea1ea217ec311121a23dc1a688c885d7058c01f423184620af216ec0f90255099e0e682fe841300f45e241ef930e24b4696875c83071f843e080510fd900fe01f816a82ff0824270416782fe025400f414f89fa07340b340bb882233f2058c1e303c20104026403f878200fa031caf515da02ec57f403f82d20f0c0318387007e04640ad80b119ca01ec01b81bd037206fa077cb39166e2c24596839d08c213740c140b183f2030a04bcaeb15c22bb419b8ad2807f0f0c031803f02d231c427885c2807f0f0c03180b1013a025c01f83c30706099c0b48423077a0e4c1e18c710b86339407181ef00ba071440040b188460ef41c983e107ae0f0c27e828b027a05440b482a918e2170c1c3814f06fe158416e8bf700ba02c405a836481630a2c09e835301de02c4071804d1002057c0e142dd98ee0d7c03080af00ba32a440042d388260d32132c4a5093e00aa0bfc2eb003d05760e681dc80c70d8c031414f868e0b4c1a5406380c605740a6814f0a4a0bf4287415f8002337a0aec06302ba05a42928b7b01ae1094204823f0a1e03bc19980e307860e040bf815f098a0b741718061090d05fe0b0826502fe0cc20aec52502d207e40ae811700c60b761aa823e80bb2ba402e82dd165107e604881f8866301ec06140e3854a0cc2028c0e300a10d961af8d1506d9018e0318363867a14921aec3ef07d62432175c04d0b81099e1be837106ee268a031c3c100c507e604b805e80c7018c29240b5839a0a2c19c815107ae02d41de41bd839a0d8a05ac3c3016906be03a812a816b2df42788b5e80c705a41c2806306f6018c0b484250516058413380b50012025c19c823e816b0bac2518169084a018c0b081af04ce0e14145819703ba05341e1807b06fe04aa031c1690516057c0ad80b505d6128c24e840909f6109409e81bd098a34540fc806300c20ef41c88487005502d60038005012e02d41ae823e837b10940568365046506be0b481bd070a06bc1bdc111022e07e404b837b018506be212816104ca099c15281ae86f7025c1b3c035047d06be20484fb027a0bac24e836705d6127425184c506d600ac0d7836303f106be17181af090d07e607e801f012208fa0dec1f91a2a0bac0de837986be0db65c880fc837b08fc0488c47016a018402b81bc83f3057c20484fb084a0a2c09e81cd06ba0d8c11f823307260f9c0fc82ea86d70e442704367802e0d961c98b8486c70a2c665434581220d121b0c20700310c26208836706110646128819086bf004400280fc86bb04f40e68339019e)) (q (ReplayFast.packedGroup 6 0x2365938af500c602341a785bd16720bb459e4055881e0ebc2f68a8314e2015455640bd91ca23b418f8cfd017a05ea0a3c0bb02d1043e2a0822a8177148401c403f837a08cc0c1401984020a8409f8019039e0a14199403d840617ea01cc039007e02ec01e889b003a20aa05dc03901020acc60c803f07da0ddc21685b70a7a16d42a081ef0176043c44d40bb925a255c0858251017604dc1e2897a821f05a4477812d105500fe01f808100720acc60c82f90b6617e45b885b506ee0fb40c98890807f020401c82b318320fb417c85b30bf217342da8b7106ee0cc401c8081056630641f6803d05f216cc5b885f90b6a0ddc0b4810f007e04b60de800b0305043e17c85b50b662dc42fc837707da096207ecbcb19ea03f201fc193104500f60b58039810200e401e8359007e058c29183ed081e0ddc21685b5168a1e7c0ae82d104aa142c45f403f810200f41ac803f018e043c0b183ed047d043e063808102c606ec10f8065163e047c0ed8808807f058c1f6840f085e00fc2da8b450a460b74162403f82c6148c1f6840f085e16d45a285b316860b145c980a5007e060c468834d123100fe40a834d10a900f6040803d025a1c8c1ac8c570b6a1504291830e807b0ddc1f68199081e10b42da8541007a031c39a86e50a46051c42a403d8b6a1504291803d064a1df201ec6e5007d00e601c85230079013627785a4807b058c01e808106b20fb4209842f0b6617e42e68179050204f43c682970f1201341008bdb16ea08940af81d3001a06c4123404d8f3a0d343c5403d82c602041ac83ed082610bc2d985f90b9a05e401e80c7009a1f1c1a687b4809b031c1bb83ed082602041ac842f0b662dc42fc85b502f201340c987d8809b0fb4209808106b210bc2da8b450b6617e40bc8c07069a095428c84b11a161e0a01ec08106b20fb4209842f0b6617e42e681790f4602041ac83ed02f20b4c11b81bb1802087a01cc52306ee0bf41f68413085e16cc2fc85b516e200e401e81930e3100f61f68413085e16cc2fc85cd0b6a15041938bfd0146036412788888073148c1ba82fd08260fb421585b30bf2173401e804d00721d4c06381e28073104c1f6842b0b6617e45b885b50146031c01c404d8e4e028c46f403d88260bf41f6842b0b662dc42fc85b5009a031c087803903261daa01cc41307da064c1a6873c801f031c0e6827f053604fc0d18b670072077c13a800f1a0a060c01e834f055e03dc1c2812a821f104c1f680a30636064c49c404d82ca08b402682490e65013613f829b027e080465681d1095217ec08a810f034631a414e8c730099092620983ed085616d45a282e2845b104c1f6842b0b6a15045fe80a301b2093c11641e381460c6c48f41e183c6078413581cf030e036c12442fd81020d6207fc8db01fe1eb20a3c18505fa051c092433396ea036c58c43318326253a12cc8e5032713e418f84b916b22ef41ad83af04b214a20bcc29505a1044e14f813d050e05e41008b7b162202d4084802b0226089c0c9801f044a074c0af42f1897232ca040c2f10102001c4474309897225f2179cb6112450bc6290800701022294178808102c60dfc2098309086216d42a085b30bf2001c09a889f06a632fc43f42f185e21484003808111490bc600380810f26020400380b9113d09be37d8b610f7104d617887168177255c4ca892d04a204d2040c08104de2b6c258851d0a42001c044c3ed1132224424d84330b6616d45b8858f017602f45d0408186fe022417980808233046460742f382c6001c44d82f90b6617e45b882f304e709cc43e42f3996a0cc444840818102023e291816a81030204292816301110206003808111321c54051889a8103001c044815304de0bcc209833306821c840478081078222c21a0c2f90b6617e400380a30e2632fc38c433385f216d42a0800707da04641a98c0f0e020c9e372833284e732fc448408999aa0dd404480070f3e001c3c7800707da104c21885b30bf2148c3ce8d6904aa2ef43ca408986fe02240b4826f000e0fb420a827308610226137816907da105421885b31686022400383ed082a10c42d98b431176040407f888116220c9c1a6852311510cc625c833084e716cc5a1841501fe0fb419782990b662dc45a188ab015633f40aa84b102021fe40d28c9b179906860d28c0f048e04040d08272866f263c1a68924865f0cbc4454327864e21ea199cb6110f10cc605280ba865f2e644404327973221c2192c34d0e890c3e1d288be84df09bc003885c8613148c69f42f196c221ba16dc8c516c21ca2137c37f000e09bc1f68091075a219c3278cd709361c3c290886908260be46b485b30b6a09545a18b45189e2e6c1e08bad09ba12cc25a886109ca0b6c2ee84f3198a0bc2179c521000e22fc3cf8cd702c61c8a178c1630f110b8e1a0834d0e490b7620a83ed052225d41a68920858b1fb467f87c0845b08b446741b5890606d2137c523012108fe47082910f6508861be826e841b0a2c192417b87f205ea104c289065d057e110815e83b70a145f541af8a06049a0ccc00706b1060e0e6855082f30a7c162417583b605e20b6c2a505e5057624d88be8123001c42d405b8332010401e823e806b00cc1b3401d830a305c00e81bf00b6003404882fc803b00d400e8c8282970a5c18040ef972e04da06ec0790362) (ReplayFast.packedGroup 6 0x4fc0e38c6303162c7401580a1025203e40228495184a03fc19f837f00ba018404b812f03ed02f60db80bd04d62dd20dcc3c306b106d61bf87010fe601a43fb40bd817a06da0d8c09904c5064e2da85410b6617e41d288890b9a22fa01cc26b040200e20c6c1a9038905ce0b98700830b09f4152816305922e940bac26b03f505ce60487f6828f02bc05682a5027e071c0e281e9031609a207fc1d30b81035e15280d7013208cc049812881d31f1c00c87ec803b0ca400e409187820fbc1f587de80cb0fbc1f589be809b0e3408383eb082a04ec1b7842d057216cc2da825b1686167c29481731725004e0098065007a1e8429088d10122233c1f7804c8123148c032404d9732231a013c09119e1004e01e80650a42009c00983ef052201340cc817911c2334c404404d882a0fbc21785b3168621a445d810103762162009c4150a46246400985b3057a051c48683c11221004e5a1825311be0a5c00940278a421ecc02685230f620fbc13e80270dea03a421987a881d3104c11887ab0b6616d45a182e5078203fc00c87a2804f09f409e87890332321c04e801901d21e8c14b8201044a075c0af80b1004e079a048c54b086501960b4803d807a0dfc032829b012223442098175119e0fbc21888570b6a09fc0b181990a821c9400c8315074a230424b808703c21fea0bac52300c900f6032809102c6148c13e8175033200542da81850676246400c803d11bd061639a8019007a1c9a0bac70f002a16d443382e50b6617e44348859197e217a048c52100cb230c032801d11c501960c6809106fe0f240b585b70a7a0acc42d8c8700ca036446987ff030a05d20c6c8ef01220acc00c88d310b6334c3ff418985ae0c0a0c0c1c505ea2e8a02ec05d16fa07120bbc18d044905d611781b9021604cc03581c282e70d5c15d417186de2622029c2c100a60e3c19085ec82bb073c2e0414f990e14f45a0414785c20b7c47a83c5121903de00280f68287124c0244137902207fc40d405b851e10245ff805a826b09ac087c20500ed03760c481c6819b05c40b9857481770c7c25c83508113073414f8360810309e412e407b827a0a2c0a74031801e147400e804d130a0074026888f003a022405d8081024e013403d894d02160dfc410818507de018c2db853d0b6a0ea411a80d901e604cc4bf806d070a0e341d08031030102ee007808d8a3a0204044801d009a248c1ac894d021609441ac8d31011a018c2db853d026e0f144bb408d9302261449182f712fd02260268089017601ea044c04d02d101ee0b5804d8a42003e007801d130e148c040801d001e26dc026896113760fbc03d816313760fbc03185b5168a22942a0810b0ece2d1c1d28c37011203640438497126a306c421404d8a46020400e800f136e26ec1f780630b6a1504452804d0faa058c3b38b4716c203641278934809b09fc1f780630b6a2d142d98b43020e3154609825511fe0294285849716b6068c06e8766801f0234007801d01020acc4a6801988260a4c277804d07963142007c08d001e033400c80bb803a238c447812d1041006600e87c9020e0c24659400f819a0234007801d021e02ec00c888e8177007409a80630b6a150405d410f821e04d61f88756821f05e43e440cd811a00740408980811b148c007c00f1a62003c0468d3e801f1494007808d82c60232007c081003a023409380630b6617e42e685b5001e26144a68541027e1d5c05d88e3111e080423c82850002043a007c081003a049c03185b30bf217342da8b450a82003c3a4895f074a30dc043887f092e2d9c46b400f803a0204046812700c616d42a0800f0eca2d844518933018e23f2007c01d00c616d409f8413001e09f41728717019a1ca2007c01d0a82020409a827f06fe0b6c0078b5b092e1cec13c8c40811b0074040808d07de34cc4da8107196612e44d6408d803a023417e81790f9205e400e80630b6617e43d387d30f26073414585cd0f860a7c09e84130102031c3dc837f04f2310424b81a301ba09d41038b53181e1e12046cd3f003a050c046817900c61f4c2d985b50bf215042e6826f0f861e4c14282e4828700740408763136a1f3c4c0827b005e0c2c67488f8809b1734085804c8247057c05ec1d3003d02ee1798756811b1d9c0bc86fa807b0a1409f82a104022f6c5ba8225007a057a044c25105cd019627e820d048a050c0da8c7080c7103c217405585fe007a01cc2a902b9007601c8147003a02ec28e8089096231c200ec0390a3a00e40a38199081e0fb41bb842d0b662dc405d82a9027e13f41c2816b0516023405e81cd029e00744148c71032632ac626817516a100760408039028e0fb40cc8377081e10b405d85b316e2167c0b5813f070a023405e82a909fa13dc63884b1032632ac1118453003a0c7c67e835b014a0b5c2e1812319b601942e181010332103c21384fd00aa0ed4031838b02ed007600e8822832712c4145813f029e07340cc840f0552020419b8cfd014a05760fd85c2817b0fb41bb840f085a16d45a2858f11ca23b418f8d6902f633fc27b8257010e230c2f68c6f071a239a046c3ed03320ddc207842d0b6a16cc5b8816b0516163c154813f09fa31c425880bd039a053c25f84bd08f204b4180820700560cdc229831f19fa0d6c05282d905ae170c08a8243068a023402a84f71051))) (q (q (ReplayFast.packedGroup 6 0x94403b83ef0052003c031810b0b6e053c44d404b805200f4028899504f2012c03bc1991135012e014837f000a003c009840f1882226c24b828b039a05a404e81e5025a2bec04b403d807a0dfc0148523015200a41e485b31686058c3f68cf1139500f6014800f002626840ac889a80030a7c145813d039a0c04643809d16ce07741758001008201dc0cb82ff16a6303a005c00b0646303a009c013007a02b402582a7072a0664093854110ce16d402882e1061a020c057404b815a02c439983ef002600f413c872b061a16d45a2850b092e01443968371005213141e28387009502b629180ac8163004c0b180ac815f0d742198900815b216c0148363001d02ae01488b28153066445f408d8dfe0a9c3f24083877e23c2009c083015a02ac018837f0106023400982a704da1bd41e487a30b6a2d143d28281052e02a43d883ef04f2142c3c48497013a321c075878118d602c413580ae811b020c04640af8356091a055c083015602b60cc87888157020c05580130f6201243d540ab810600c419e87888153148c3d2408d80521eca041c083017202340cc885e811b0dfc05480838052020c0cc8868810700a4041891907de009c48440838052148c4774029800a14840b580290a4202b43db8083011a21ac00380ab015d02b60a98cd4810700a401e8cd4805300a416a406580ca01fc041402980520f0401480070a42224c02885210a3a2262014c0ad0a420acc2078cd5006200a41bf80ab112202ec13c830d188216e424b8589017a0afc1658189111902f604b814d055a0f141f083871a8502ee66a851d015a14840188029113202ae1548427190e01ec07880eb0466038c1a181748053148442d85210a3a0acc2078031015a083c643809d01d60dfc05582791882125c0148096815b14841598cd50a3a14841078031015a02bc4498049113102be15484fd0516321c0e682ff00b902b629080ab0092239a055c52111d9028615e81710791027e0e6827f16ce30ac08d408b8156032c045409981de103c1be842a812f0f14608409380b2047a048c92104a61f02044c141011101c609f826680df004c4664065812a057202ec33900f901360ad82ae8093067c16f40458ea611ec3a640438e8a173439b403984e6226a00ac293017500363e387ed0b9a1f92004cb130ed5001600281690012083c0638012801300140b4800900720d6400a8005001a0fbc14880431846009c44040438086220c0268880801b002401c8359002a00340228c2306fe0f242d98b4304a62222022c107008a0fac1bf83c90b662d0c45d852113a1011600281790522010c29089748073002400a800d041e004c29083c1022600e41f78291065d00e601c83eb13a202e40324039852225d45cc8964802b00140b48009001a001400a83ef00720d6403185b30bf2010c3c685cd0a421e7a01cc3ef000a083c009852102261e7c3c6837f05de12e43ca4015800a00e402185210029010e15a824e807300141bf820f0026148408980910fda1f1c17784b90fb1005607487e4801b148c002816880130594002c031041e004c00280c718ce0022002c031041e004c004800d000a02641e08163046e2f2411980390a4900160b58009041e004c13e80ed0086002413e820f002603b402483c106b20014290800d00ba01bc13583dd02da10ec5b18d13010e011400a406f80920a94119805d02ea038a02ec049054a04fc0bb8109044e0894255815f03a6027c00f8d1303ea0f7426080e319b60632002c009041e004c13e80ed00860012024c2cd01ea339c1e283870b8d010e13e82a5027e080432e824f044a2dd4091400586fe083c00982a504fa002407683c10a420f242da804304d60124002823302da10ec09a4005800a03d4164805d078a0e1c0954049840a09ac07682a500de08cc0b681f1017a10ec0248d511a3501be16680f519ce1982021c27d02e60036004851d114e083c009808f18de03cc00680431a962dfc0378229047207540b6406f823a0822006c0f3114e0a24152821d0132003409a822680130024018405d869e333a004c20f0026002419a820102d609f41278b7508022c42004c20f0026002427e852102d6035c037803905060172037c4fd054a02b405781b103da31c202ec20f00260024290816b01ae0a1c02e82a5027e13f401c82750b8631c411381eb188a071202ec5210fe10026004805d075a0f1a006c0ad015e0032004c20f0026002405680af00de058c04c82610a4a09c4126406f80ba083c009816b018e148c04b8087001202b4152813f00e206d2004c20f00260a940048163080e026404985250a1e0cf42508287001a02840d3806f038902860ca8c91192e043a004c20f002601740b580c70a46025c04380ff054a04fc00480718a4609f406380a1063201c4037831704e20d240848cd8814309f40e2818d038e318c0d38001031609c400f820b02dd025e69e8063008b064c38980190e4500260b5852304fa031c1d682a5030a05841ea83dd001235445f18c8d024a01140e54009836e02f413581d30012324404f8c8c80bb06e4107801306b2035c0b58523033201741078013015e008c0b5827d036a025c0a3405d86b2083c00982a51972044408b80d702d609f41db80bd030206a402e809780ea00dc667405d86b2083c00982a51972044406b8b7b084a) (ReplayFast.packedGroup 6 0x143ad40a7800a1dea051c0050ebd02860028740813700143b64099800a214a04bc0051091025600287088123001441f408d800a271a041c005137901fe002896280fb00144c64077800a2112034c00511f5019e002873080c700144824061800a23aa02dc005126d015e00287e880a700144d44051800a267a026c0050fd5012e00289b8808b00144ec4043800a245a01ec005117900e600289aa806b00144d34031800a2692017c00511e500a6002889c804f342c013802504be00a2016c1a5038900a614f8cba804f009c096818300ae2f0a013c183034a01fc5e28c3b030e0702012c1cd1a322d5200ec3fb06d20c7c1ad83af07a5006600287d70fd5004e002894919de2762007c005138e34a449b400d800a225a005c061018203245674003800a000a003c9c9000b0014003400983460122003c009003a002c00680a308260fbc007800706fe10c418a886f0b6a16e424b85410b122d1c1d280d9010e198415f82cb10da01b426b83068013002c0068009004d002e00e8027001a0fbc003800b00261c441bf819918a6006437b80250e6d0076013800d000e002c0148745001221ea006c007002600b41f88027001a00d41bf88790332314c00c87bf123e08f4409400d804e001c014800c801f00bc007801d0826001c0188009046221ca018c02f001e007420980070462249a017c00f07de007420980070016004c014871106fe066421885b30bf2010c39c8c530dee009611e8702801f00b41f8801d0826001c014842f0b6616d42fc8541001e00bc19e83f1003a104c21785b50a8216cc2fc800710e60094438402f927a24e4012c02518fd00b6003800b006a1d0a00ec007001600a449f874506fe0074034894a803b00a4003800f067a21ea003c02d082600e400e8035008a007401a8007005a00c41f78279082610bc2dc85890b6617e401785cd00161d2c01e83c50e8d00f616b84d7044100c6005875300320664390402d803a00d4003802d001600a43aa877d04a200c40cc872280630fbc014800b021602641e28760800f007401a8007005b0a9c02240098026066413f82fb18ad001e01a801d008a009c0038279003a00d401e802f00120fbc0bc802d0062002c3804031847a004a016c00b0de5002624b800b002600b40184007803a00d4013803d000e002c39040078052002c0078013000e073413f802d001230ac252849f008e052c033804d0495011e0e6827f029606cc132802c807b002c014877d04f200f4022c3c1024d00f600580290efa0fbc007801300c616d45a2850b092e1c8c016c1a30059002600586ff052a0022016c04902c9007601e84130072002c01a8d3d007a104c21785b5168a16cc2fc801d008a17340cc871b001634f4209842f0b6617e42e6819903b21c8200ec00b006a34f401e8413085e16d42a08395001600740cc871b006a0074093800b1a7a00f4209842f0b6a2d1400981d90e162fd408c82b6803b002c01a8d3d007a01f4209842f0b662d0c0188013003a1d643b7804704f200bc37e8497005a1c6c024c13f053e073413f8b6704ea026c04a8207046602cc00f401d875a002c69e8413085e16cc5a1801303b2011c046823d003900f601a803d00520a9c0cc80390822272c02888b2807b002c014877100a21df201cc3f1058610ba01ac523004f002c0b5401d80161c1c024870a801700740b180290a4a001400580130052003c0ac886a803b007400580050052003c0098039004e0fbc0058005006900e600e83ef00160014014800f00261f04496841506fe10c443d85b3000e2d0c0008090806b05e45cc819910e1009e3db878b0332001c00c80010f6900760058005007a013c3df80b912710036291894a8017003413c805107de002c01384130052003c009842f005e16d424b8b45058e142427384e3006a0d640b1801d07821e5a00ec413085e16cc2fc8b4309f2007409d829516261c7c45d8c0b0a2e0334053810308ee122c0294035806a004c014800f0016003413c8027005e125c163841307de10bc2d98b4304da011c0b1878c806b003413c8027002600a4007800b005e125c163803906b2012c1e080348097009c006801307de104c2178ceb0b6500e60058027001a004c014800f04f200bc24b82c707de104c21785b31686011c01a83c5002600a4007800b001a009c20983ef085e16d45a28279005e125c16385b31686011c0b185090b6e14f43c880770202303c3bf403580a2058c3cb400d8016058c0068007006a00e2006c03500160014014800f00260dfc1e485b30bf2003401cc00b0a461e72006c02902b200040064035804e0a54589800b06fe0f242d98b4304a6148c009896517ea211a005c0290016140c292400b804e002c01a803912aa0dfc4c78cbf0c06164c1e4403980720f041ac4039802600a40078159004e09b443e4035801600d40cc8029004e104c05085b30bf200e201ac00b004e00a4007801304da25540ac887c801705a40148525002600a4007800502b2016c3f881a5001600d40e14027807a0fbc0258083004e06640b1802911160a443cf402784f20fbc03185b5168a142c24b80130052003c16380268107012c01e8051010606bc0cc83c10155020e1f780050052003c00983ad0002009e0b180290f3e009c455407780da026410b8132809700f4014804b12ae)) (q (ReplayFast.packedGroup 6 0x2b64268819519660944095400f801a000c0b8802d001d00560068523024e041c005816315aa04840168521020e055c021400d8a46049c08382ab00160a040b1813d0a42003400a89ed15aa02cc00e8120802b148400a401d813202ec0e6824318b1005600180bd013202ec0368052801b14842918127020e0aac0b1813d1872024c00680b3013200a405d819d18b200d40198072801b14842918127020e000c024809900da02ea000c001004d002e00a80310a46049c00580030019002e00e800b00d600dc0e2400d817a02ac1e2800c803b0054005801b8006003e290803c801700540188523024e0f140058003017a02ac006c2f7012d002e03580150062305c1e28523024e058c0a2800b003a015c17b8124801701ac00a8031182e14841e28523024e106c083800b014a05542a68553168a180c0098bdf001d002e035801b0016030c097814d0019006e01883c500d6071c0c3838500d6305c2918281013a321c155835f01fa006c0bd4015878600c2006c0bf01922bda002c0050a42002600a8060800b0034002852300f100160068067000a148c0b1807119ae00bc0628497001201a405d8cfb00ca036c00f40098012009c048406782e208f4059401f8b0a007a006c52502d601dc006809f00c10016002801500c2001600181630a460014033807b0232335c06281290182125c004811a80f7058c03381530006011c073807982da08f4055407782c602b2017c07501be00ba03ac16b000614840538071029e028402e826d0782043a038c16500cf025411e806680db02e45fa8076804b0094020816e804b09fc0b78025178d017602e805f805e028202ec08f022201740c5812d02be094413b82a318fe0c4c29f8549004217e42fb8045197e003a02ec1190136048c07681490a7e17e42908181197e020a029c251015d014604b812517ea044a01bc171034a02ca019c033006e0612024c137013203940574047805e0072011c305004500060638000803f0a8400f403f84ee01d201cc29f0341006e00d8b788023004407b40218a3a000c29082d5078204740cb816900f60084643800c806b073413f829904e900c60368022805f00c40178b770006051429180e902ca000c0a2813f00de335c077804700f20c44125403196ee00c4001814b052600d2018c003006203a42918b768063000c037800316ee00bc13f8b5b0bfa00c401ac52101ad00c65de805a805f000c079402982fa00a40588003017a084410a80b304fe14842918251013202ac05780bb052e07345c181df0bd6141a014c163000602f410982150a46064a011c0f5007e028c0bc80df0a46014c5a38cd7018a14fc0148031092e14842fc80390046050465f80348047008c01f8165009200ba01fc0f502c6042c2908039017200d2002c00501c2028200ec10102c6028200ac01500f6140c0b94015801a01ec00a815902d5005602880f9003a003400a807b0006017401f815b001a01ec03882a500fa07e4042805e80fb073415881f0807f03e40288015001a01ec152801d000603ac02e823319720acc1368135007e02b202ec409051a07340c680f100b9007603e80a9003a000c69680ea803b04e425c841d09f214fc2a485f916e232fc2898cfd026a00740528cb505650056006807b09f60a940448cab026a03ac00a8427084a014413682b2802b05ac152800d00f601c40688161014a01f4044813502b203e400a851d00a101ee006813f01fe050c29284fd084e2ddc054828b00f6000c07580e3019e0354643815107ce03e4043831d0169038e0068b77015214940cc842701c600345bb80a90a4a01ec0cc8427054a056c28d8167022e04540ba416785160d140b38024833306f405641438286100c2038003032f047403080ad004e00320a1c003015203fc66b811107fe03e2042c1d3183e02140f8843b0892050a0cac1011966035a0c9c0ab1946025208ec0eb01fe04740c88134831b0a2c68f418b81ce06440a7417b82f6046a070c0e101d9062627c84f70089044607580a9023a039c07f401f81b633d400f40cd84a2035a01ec0f3007a044413680cc82af108414a82cf02ad05ee0b6815d032201ba05ac17b0af233fa04fc089007d00861508cb500420de203ac1ff01be340a020c165000604040e6829904fe04f404e8c8705d20b1c0ee82eb01b2015c0eb817d0082065c13c81fd00ea040c128821b0ada17e429080198032013203ac16504fe07346878299013a321c000809f016a063407e83c500e900661498018830b097c6704005800a34020c1c00519f104de0028136830300141954179800a08620bbc0051a4505ce0028b7282e30014432416f800a1eba0b6c0051229057e002877882bb001446e414f800a1d420a5c0051239051e002895c828300144ac4135800a254a096c00512e104ae0028972825300144d84125800a1f72091c00512d104760028992823700144854119800a2732089c005139d044600288b4821f00143b9410b800a1f2a084c0050fa1040e00287c4820300143de40ff800a267207cc005130503d6002897881e7001443b40ef800a24c2076c005127503ae002892a81d300144a340d7800a2522066c005110d032e002879a8183001445740bd800a204205dc005100902ce00287f4816300143c340af800a206a056c005104d02ae00288508153) (q (ReplayFast.packedGroup 4 0x14001816307820172003c165009e001c06580210a4a001c005809d008202dc012400b800e00842928003008e015c0848cff0bd617e40b7800b0206009c058400b80420062003c00b0042003c003806d00c5003e010818f0172010c00780390131003e0a981690a46008405c80030a9a2d141e080128017054c0b281690042002c2918281000605dc00a8105002e011406b819104a2044c2018007031e003c32f8130802f000c05c805b002a33142a78571020a32cc258854d0172054c0b4802102ee148c0c482ab027609440ff823b0336060c04681f30392020200ac021025602e403f400f86e6022a006c5210a46003400d8127020e106c001800b02ee31542a68b45002a0434007804501ae04c467f80d9190e012a00ac523024e0034083812b05e201fa007c10d01990036006800f002a303c0b84015801a148c09381070002148402181831965003e007800d0a460aac00181630bc2024c1038521002a0004643806900de05b40218d4d19fd0056007816300b20034290809301a6005c291812702e2000c2918163034a2fd40df804501ae16fc19682f700a1003e291800d001e058c140800b0006049c00a801d0002007c155813d01ba07140d581ad0482047c0e880d302fe00aa00fc1070a42010c56c84d11965007608381210a42) (ReplayFast.packedGroup 3 0x40b480090003000c0038359000201d4017805f00161484002805d007a004c047827f00220034062814919ae125c2a181a30ade003c01f826d02fa3284021400f84fe040c0a3815d0536003a002c001000a0592009c001005e001c001805f0016148403a835900ba023c00680c50292135c26c84cd0a7e15142a185f90b1214f4583825102560f1420c80310046144c1d88132801f2d9c0e6806500760152006c04500ae09b4002812c801703ec000c007001a001c0b1800100060d64023810304da148402640018002001c006400182c602c40b180cb000e058c291800102dd001e0038009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18665 : (runProg 6 (evenMask 217) (s18665,get4 s18665 0) p18665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have good : Claims4 f s18665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5330 u20 20) u23 23),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),(R Z6024 u123 123),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2361 109),Z3884⟩,⟨⟨(R u65 Z227 65),(R (R Z5446 u22 22) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1529 93),(R Z6500 u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2613 113),Z4444⟩,⟨⟨Z512,(R (R Z5559 u23 23) u103 103),Z512,Z512⟩,⟨Z1837,Z7180,Z1837,Z1837⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5073 u20 20) u22 22)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5719 u32 32),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3639,(R (R Z5194 u20 20) u23 23)⟩⟩,⟨⟨⟨Z35,(R (R Z5364 u20 20) u32 32),Z35,Z35⟩,⟨Z1350,Z6136,Z1350,Z1350⟩,(R u45 Z2398 45),(R Z4172 u112 112)⟩,⟨⟨(R Z295 u72 72),(R Z5475 u22 22),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1591 93),Z6572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2777,(R Z4527 u32 32)⟩,⟨⟨(R Z561 u76 76),Z5597,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1894,(R Z7689 u92 92),Z1894,Z1894⟩,(R u128 (R u124 Z3297 124) 128),(R Z5100 u22 22)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5752 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R Z2158 u44 44),Z3718,(R Z5222 u23 23)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5388 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1400,Z6220,Z1400,Z1400⟩,(R u113 Z2511 113),Z4247⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5509 u23 23),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1723,Z6676,Z1723,Z1723⟩,(R (R Z2834 u103 103) u120 120),(R Z4572 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5638 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1966,Z3452,(R Z5122 u112 112)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5823 u103 103) u112 112),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u124 (R u108 Z2271 108) 124),Z3767,Z5246⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5424 u22 22) u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1486 93),(R Z6380 u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2530 49),(R (R Z4351 u22 22) u112 112)⟩,⟨⟨(R u12 Z472 12),(R Z5531 u23 23),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1791,Z6840,Z1791,Z1791⟩,(R (R Z2942 u122 122) u123 123),(R Z4675 u112 112)⟩,⟨⟨Z776,Z5679,Z776,Z776⟩,Z2002,Z3498,Z5156⟩,⟨⟨(R Z1144 u88 88),(R Z5942 u122 122),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2322 109),Z3855,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5339 u20 20) u23 23),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1293 93),Z6052,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2365 109),(R Z4132 u22 22)⟩,⟨⟨(R u8 Z249 8),(R Z5452 u22 22),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1533 93),(R Z6516 u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2652 u20 20) u60 60),Z4467⟩,⟨⟨(R u12 Z520 12),(R (R Z5565 u23 23) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1845,(R Z7266 u116 116),Z1845,Z1845⟩,(R Z3181 u64 64),(R (R Z5083 u20 20) u112 112)⟩,⟨⟨Z922,(R (R Z5725 u32 32) u103 103),Z922,Z922⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3656,(R (R Z5208 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5371 u20 20) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1357 u92 92) u122 122),Z6154,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R (R Z2433 u103 103) u112 112),Z4188⟩,⟨⟨(R u8 Z307 8),(R (R Z5486 u22 22) u103 103),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u93 Z1595 93),(R Z6592 u122 122),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2781 u120 120),(R (R Z4535 u32 32) u112 112)⟩,⟨⟨(R u12 Z567 12),(R Z5602 u32 32),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1924,Z7733,Z1924,Z1924⟩,Z3321,(R Z5106 u23 23)⟩,⟨⟨Z969,(R Z5781 u112 112),Z969,Z969⟩,Z2180,Z3733,(R (R Z5227 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5398 u20 20) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1409 u92 92) u123 123),Z6244,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,(R u113 Z2515 113),(R Z4280 u20 20)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5514 u23 23),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1737,(R (R Z6704 u122 122) u123 123),Z1737,Z1737⟩,(R Z2839 u103 103),(R Z4604 u112 112)⟩,⟨⟨(R Z694 u16 16),(R Z5646 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1973,Z3458,Z5129⟩,⟨⟨Z1042,(R (R Z5831 u103 103) u112 112),Z1042,Z1042⟩,(R u45 Z2297 45),Z3793,(R Z5259 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5430 u22 22) u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1492 93),(R Z6396 u123 123),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2555 113),(R (R Z4379 u23 23) u32 32)⟩,⟨⟨Z491,(R (R Z5536 u23 23) u32 32),Z491,Z491⟩,⟨Z1815,(R Z6857 u116 116),Z1815,Z1815⟩,Z2965,(R Z4704 u112 112)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z5688 u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,(R u56 Z2033 56),Z3506,(R Z5166 u103 103)⟩,⟨⟨Z1186,Z5968,Z1186,Z1186⟩,Z2329,Z3868,(R Z5305 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5347 u20 20) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1318,(R Z6080 u116 116),Z1318,Z1318⟩,(R u45 Z2384 45),(R Z4146 u32 32)⟩,⟨⟨Z281,(R (R (R Z5456 u22 22) u32 32) u103 103),Z281,Z281⟩,⟨(R u29 Z1565 29),Z6533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2714 113),Z4511⟩,⟨⟨Z551,(R Z5575 u23 23),Z551,Z551⟩,⟨Z1851,(R Z7514 u92 92),Z1851,Z1851⟩,Z3211,(R Z5089 u22 22)⟩,⟨⟨Z927,(R Z5732 u32 32),Z927,Z927⟩,(R u109 Z2121 109),Z3675,(R Z5212 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5375 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,Z6180,Z1368,Z1368⟩,(R (R Z2459 u16 16) u64 64),Z4203⟩,⟨⟨(R Z347 u72 72),(R Z5492 u22 22),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2787,(R Z4548 u32 32)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5620 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1943,(R Z7770 u116 116),Z1943,Z1943⟩,Z3331,(R (R Z5110 u23 23) u112 112)⟩,⟨⟨Z979,(R Z5797 u112 112),Z979,Z979⟩,Z2209,Z3756,(R Z5233 u23 23)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5410 u20 20) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u12 Z1416 12),Z6264,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2521 113),(R (R Z4326 u22 22) u32 32)⟩,⟨⟨(R u65 Z446 65),(R Z5520 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1761,Z6740,Z1761,Z1761⟩,(R u56 (R u24 Z2847 24) 56),(R Z4628 u103 103)⟩,⟨⟨Z722,(R Z5657 u32 32),Z722,Z722⟩,Z1983,Z3464,(R Z5133 u112 112)⟩,⟨⟨(R u93 Z1077 93),Z5852,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2303 45),Z3842,(R Z5280 u112 112)⟩⟩,⟨⟨⟨Z183,(R (R Z5435 u22 22) u103 103),Z183,Z183⟩,⟨(R u93 Z1496 93),Z6417,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2577 49),(R (R Z4404 u23 23) u112 112)⟩,⟨⟨Z503,(R (R Z5543 u23 23) u103 103),Z503,Z503⟩,⟨Z1821,Z6951,Z1821,Z1821⟩,(R Z3021 u60 60),Z4732⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5700 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u8 Z2039 8),Z3575,Z5177⟩,⟨⟨(R Z1195 u88 88),Z5992,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2333 45),Z3876,(R (R (R Z5316 u20 20) u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5356 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,Z6104,Z1327,Z1327⟩,(R u45 Z2394 45),(R Z4159 u103 103)⟩,⟨⟨Z291,(R (R Z5462 u22 22) u32 32),Z291,Z291⟩,⟨(R u93 Z1581 93),Z6552,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 Z2736 56),(R Z4520 u32 32)⟩,⟨⟨Z557,(R Z5586 u23 23),Z557,Z557⟩,⟨(R u108 Z1862 108),Z7542,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3235 u64 64),(R (R Z5094 u22 22) u103 103)⟩,⟨⟨Z934,(R Z5741 u32 32),Z934,Z934⟩,Z2136,Z3703,(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5381 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,Z6200,Z1380,Z1380⟩,(R u113 Z2506 113),(R Z4224 u103 103)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5498 u22 22),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6656 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u56 Z2795 56),(R Z4559 u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5630 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1960,(R (R Z7806 u116 116) u123 123),Z1960,Z1960⟩,Z3341,(R Z5116 u32 32)⟩,⟨⟨Z988,(R Z5810 u112 112),Z988,Z988⟩,(R u108 Z2222 108),Z3761,Z5238⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5419 u22 22) u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1475 29),(R Z6284 u122 122),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2525 49),(R (R Z4340 u22 22) u103 103)⟩,⟨⟨Z459,(R (R Z5524 u23 23) u103 103),Z459,Z459⟩,⟨Z1782,(R Z6773 u116 116),Z1782,Z1782⟩,(R u56 (R u24 Z2856 24) 56),(R Z4644 u103 103)⟩,⟨⟨(R Z748 u16 16),(R Z5667 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1996,Z3489,(R Z5141 u32 32)⟩,⟨⟨Z1139,(R Z5868 u112 112),Z1139,Z1139⟩,(R u109 Z2315 109),Z3849,(R Z5290 u103 103)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5441 u22 22),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1507 29),Z6436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2587 49),(R Z4426 u32 32)⟩,⟨⟨(R Z507 u76 76),(R Z5553 u23 23),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1828,Z7087,Z1828,Z1828⟩,(R u45 (R u29 Z3121 29) 45),Z5061⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5712 u32 32) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u56 (R u8 Z2046 8) 56),Z3613,(R Z5185 u112 112)⟩,⟨⟨(R Z1199 u88 88),(R Z6008 u116 116),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2337 45),Z3880,(R (R Z5326 u20 20) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5331 u20 20) u23 23),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1286 93),Z6032,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2362 109),Z3885⟩,⟨⟨(R u65 Z233 65),(R Z5447 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1530 93),(R Z6501 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2614 113),(R Z4451 u112 112)⟩,⟨⟨(R u12 Z513 12),(R (R Z5560 u23 23) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1840 u44 44),Z7207,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z3158,(R Z5075 u20 20)⟩,⟨⟨(R Z907 u20 20),(R (R Z5720 u32 32) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3641,(R Z5195 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5365 u20 20) u32 32) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1354 u92 92),Z6140,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2420 109),Z4183⟩,⟨⟨(R Z296 u72 72),(R Z5479 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1592 93),(R Z6580 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2778,(R Z4530 u32 32)⟩,⟨⟨(R Z562 u76 76),(R Z5599 u32 32),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u109 Z1905 109),(R Z7697 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u124 Z3303 124) 128),(R Z5101 u22 22)⟩,⟨⟨(R Z960 u20 20),(R Z5753 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2159 u44 44),Z3719,(R Z5223 u23 23)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5389 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1403,(R Z6224 u122 122),Z1403,Z1403⟩,(R u113 Z2512 113),Z4251⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5510 u23 23) u32 32),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1730,(R Z6680 u122 122),Z1730,Z1730⟩,(R Z2835 u120 120),(R Z4592 u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5641,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1969,Z3454,Z5125⟩,⟨⟨(R (R Z1039 u92 92) u116 116),(R Z5826 u103 103),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u124 (R u108 Z2276 108) 124),Z3769,Z5249⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5425 u22 22) u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1488 93),Z6384,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2531 49),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R u12 Z475 12),(R (R Z5533 u23 23) u32 32),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1811,(R Z6842 u116 116),Z1811,Z1811⟩,Z2953,(R Z4676 u112 112)⟩,⟨⟨(R u80 Z806 80),(R (R Z5682 u103 103) u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,Z2003,Z3500,Z5159⟩,⟨⟨(R Z1145 u88 88),(R Z5946 u123 123),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2323 109),Z3857,(R Z5298 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5340 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1299 93),(R Z6060 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2381 u112 112),(R Z4134 u23 23)⟩,⟨⟨(R u8 Z258 8),(R Z5453 u22 22),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1534 93),(R Z6520 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2682 49),(R Z4471 u32 32)⟩,⟨⟨(R u12 Z522 12),(R (R Z5567 u23 23) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u108 Z1846 108),Z7312,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z3182 u64 64),(R Z5086 u20 20)⟩,⟨⟨Z923,(R (R Z5726 u32 32) u103 103),Z923,Z923⟩,Z2083,Z3665,(R Z5209 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5372 u20 20) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1358 u122 122),Z6156,(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R (R Z2456 u44 44) u64 64),(R Z4191 u20 20)⟩,⟨⟨(R u8 Z309 8),(R (R Z5487 u22 22) u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6596 u123 123),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R Z2782 u120 120),(R (R Z4536 u32 32) u112 112)⟩,⟨⟨(R u12 Z568 12),(R (R Z5603 u32 32) u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1936,(R Z7735 u116 116),Z1936,Z1936⟩,Z3326,(R (R Z5107 u23 23) u103 103)⟩,⟨⟨Z970,(R Z5782 u112 112),Z970,Z970⟩,(R Z2187 u122 122),Z3735,(R Z5228 u23 23)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5401 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z6252 u92 92),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,(R u113 Z2516 113),(R Z4288 u20 20)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5515 u23 23),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1749,Z6713,Z1749,Z1749⟩,(R u56 Z2841 56),(R Z4623 u103 103)⟩,⟨⟨(R Z695 u16 16),Z5652,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1974,Z3460,(R Z5130 u103 103)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5837 u103 103),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u45 Z2298 45),Z3794,(R Z5272 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5432 u22 22) u32 32),Z141,Z141⟩,⟨(R u93 Z1493 93),(R Z6408 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2558 113),(R (R Z4380 u23 23) u32 32)⟩,⟨⟨Z492,(R (R (R Z5537 u23 23) u32 32) u112 112),Z492,Z492⟩,⟨(R Z1817 u103 103),(R Z6860 u122 122),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2970 u60 60),(R Z4707 u112 112)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z5693 u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,(R u8 Z2034 8),Z3521,(R Z5170 u103 103)⟩,⟨⟨Z1187,Z5980,Z1187,Z1187⟩,(R u45 Z2330 45),Z3873,(R Z5306 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5350 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,Z6084,Z1321,Z1321⟩,(R u45 Z2385 45),(R Z4147 u32 32)⟩,⟨⟨Z282,(R (R Z5457 u22 22) u32 32),Z282,Z282⟩,⟨(R u29 Z1566 29),Z6536,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2719 113),(R Z4515 u32 32)⟩,⟨⟨Z554,(R Z5576 u23 23),Z554,Z554⟩,⟨(R u108 Z1853 108),Z7523,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3232 u64 64),(R Z5090 u22 22)⟩,⟨⟨Z929,(R (R Z5733 u32 32) u112 112),Z929,Z929⟩,(R u109 Z2122 109),Z3677,(R Z5213 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5376 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,Z6184,Z1369,Z1369⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z4207⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5493 u22 22),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6616,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 Z2789 56),(R Z4551 u32 32)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5623,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1945,(R Z7803 u116 116),Z1945,Z1945⟩,Z3333,(R Z5113 u23 23)⟩,⟨⟨Z980,Z5800,Z980,Z980⟩,(R Z2211 u44 44),Z3758,(R Z5234 u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5411 u20 20) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R Z6272 u116 116),(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,Z2522,(R (R Z4327 u22 22) u32 32)⟩,⟨⟨(R u65 Z447 65),(R (R Z5521 u23 23) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1762,Z6756,Z1762,Z1762⟩,(R u56 (R u24 Z2850 24) 56),(R (R Z4631 u103 103) u112 112)⟩,⟨⟨Z724,(R (R Z5658 u32 32) u112 112),Z724,Z724⟩,Z1984,Z3465,Z5136⟩,⟨⟨(R u93 Z1082 93),(R Z5855 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2312 45),Z3843,Z5283⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5436 u22 22),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1497 93),Z6420,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2578 49),(R Z4414 u23 23)⟩,⟨⟨Z504,(R (R Z5546 u23 23) u112 112),Z504,Z504⟩,⟨Z1822,Z7012,Z1822,Z1822⟩,(R Z3023 u60 60),(R Z5058 u22 22)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5701 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u56 (R u8 Z2040 8) 56),Z3585,(R Z5178 u112 112)⟩,⟨⟨(R Z1196 u88 88),Z5993,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2334 45),Z3877,(R (R Z5320 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5358 u20 20) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,Z6120,Z1328,Z1328⟩,(R u45 Z2395 45),(R Z4160 u103 103)⟩,⟨⟨Z292,(R (R Z5463 u22 22) u32 32),Z292,Z292⟩,⟨(R u93 Z1582 93),Z6556,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u56 Z2748 56),(R (R Z4523 u32 32) u103 103)⟩,⟨⟨Z558,Z5592,Z558,Z558⟩,⟨(R Z1867 u116 116),(R Z7543 u122 122),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3263 u123 123),(R Z5095 u22 22)⟩,⟨⟨Z936,(R Z5742 u32 32),Z936,Z936⟩,Z2144,Z3708,(R (R Z5217 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5382 u20 20) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1381,Z6204,Z1381,Z1381⟩,(R u113 Z2507 113),Z4227⟩,⟨⟨(R u8 Z354 8),(R (R Z5501 u22 22) u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6660 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2801,(R Z4560 u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5633 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1962,Z7808,Z1962,Z1962⟩,Z3395,Z5118⟩,⟨⟨Z1018,Z5816,Z1018,Z1018⟩,(R u108 Z2224 108),Z3762,Z5241⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5420 u22 22) u23 23) u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1476 29),(R Z6288 u123 123),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2526 49),(R Z4344 u22 22)⟩,⟨⟨(R u12 Z460 12),(R Z5526 u23 23),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1784,Z6798,Z1784,Z1784⟩,(R u56 (R u24 Z2859 24) 56),(R Z4655 u112 112)⟩,⟨⟨(R u80 Z755 80),(R Z5672 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1998,Z3493,(R (R Z5143 u32 32) u112 112)⟩,⟨⟨Z1140,Z5878,Z1140,Z1140⟩,(R u109 Z2316 109),Z3850,(R Z5291 u103 103)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z5442 u22 22),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1510 29),(R Z6440 u122 122),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2589 49),(R Z4427 u32 32)⟩,⟨⟨(R Z508 u76 76),(R (R Z5554 u23 23) u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1830,(R Z7089 u116 116),Z1830,Z1830⟩,(R u109 (R u93 Z3141 93) 109),Z5064⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5716 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u56 Z2047 56),Z3620,(R Z5186 u112 112)⟩,⟨⟨Z1200,Z6012,Z1200,Z1200⟩,(R u45 Z2338 45),Z3881,(R (R Z5327 u20 20) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5335 u20 20) u23 23) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1287 93),Z6036,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2363 109),Z3946⟩,⟨⟨Z244,(R Z5448 u22 22),Z244,Z244⟩,⟨(R u93 Z1531 93),(R Z6504 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2617 113),(R Z4452 u112 112)⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5561 u23 23) u103 103) u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1843 u44 44),(R Z7240 u92 92),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R Z3179 u64 64),(R Z5076 u20 20)⟩,⟨⟨Z920,(R Z5723 u32 32),Z920,Z920⟩,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z3642,(R Z5199 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5367 u20 20) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z6148 u116 116),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u109 Z2421 109),Z4184⟩,⟨⟨Z300,(R Z5480 u22 22),Z300,Z300⟩,⟨(R u93 Z1593 93),Z6584,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2779,(R Z4532 u32 32)⟩,⟨⟨(R Z563 u76 76),(R (R Z5600 u32 32) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u109 Z1906 109),(R (R Z7706 u92 92) u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z5102 u23 23)⟩,⟨⟨Z967,(R Z5756 u112 112),Z967,Z967⟩,Z2171,Z3722,(R (R Z5224 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5392 u20 20) u103 103) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1407 u92 92),(R Z6228 u123 123),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2513 113),(R (R Z4254 u20 20) u22 22)⟩,⟨⟨(R u8 Z366 8),(R Z5512 u23 23),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1735,(R Z6692 u122 122),Z1735,Z1735⟩,(R (R Z2837 u103 103) u120 120),Z4596⟩,⟨⟨Z671,Z5642,Z671,Z671⟩,Z1971,Z3455,Z5126⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5827 u103 103),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,(R u124 (R u108 Z2282 108) 124),Z3771,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5426 u22 22) u23 23) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1489 93),Z6388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),(R Z4364 u22 22)⟩,⟨⟨Z476,(R (R (R Z5534 u23 23) u32 32) u103 103),Z476,Z476⟩,⟨(R Z1813 u103 103),Z6848,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2963,(R Z4702 u112 112)⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z5685 u103 103),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,Z2030,Z3503,Z5163⟩,⟨⟨Z1146,Z5956,Z1146,Z1146⟩,(R u109 Z2325 109),Z3861,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5342 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,Z6068,Z1304,Z1304⟩,Z2382,(R Z4136 u23 23)⟩,⟨⟨(R u8 Z260 8),(R (R Z5454 u22 22) u32 32),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1535 93),(R (R Z6524 u92 92) u122 122),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2708 113),(R Z4472 u32 32)⟩,⟨⟨Z531,(R Z5570 u23 23),Z531,Z531⟩,⟨Z1848,(R Z7345 u92 92),Z1848,Z1848⟩,(R u128 Z3198 128),(R Z5087 u20 20)⟩,⟨⟨Z924,(R (R (R Z5727 u32 32) u103 103) u112 112),Z924,Z924⟩,(R u45 Z2084 45),Z3671,(R Z5210 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5373 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z6164 u123 123),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R (R Z2457 u16 16) u44 44),(R Z4195 u22 22)⟩,⟨⟨Z340,(R Z5488 u22 22),Z340,Z340⟩,⟨Z1659,(R Z6605 u116 116),Z1659,Z1659⟩,(R Z2783 u120 120),(R Z4546 u32 32)⟩,⟨⟨(R u12 Z573 12),(R Z5607 u32 32),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1937,(R Z7742 u116 116),Z1937,Z1937⟩,Z3327,(R Z5108 u23 23)⟩,⟨⟨Z971,(R Z5794 u103 103),Z971,Z971⟩,Z2189,Z3737,(R Z5229 u23 23)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5403 u20 20) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1411 u92 92) u123 123),Z6256,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,(R u113 Z2517 113),(R (R Z4296 u20 20) u112 112)⟩,⟨⟨(R u65 Z434 65),(R (R Z5516 u23 23) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1756,Z6723,Z1756,Z1756⟩,(R u56 (R u24 Z2844 24) 56),(R Z4624 u103 103)⟩,⟨⟨(R u80 Z708 80),(R Z5654 u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1975,Z3462,Z5131⟩,⟨⟨(R u93 Z1070 93),(R Z5845 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2299 45),Z3823,(R Z5277 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5433 u22 22),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1494 93),Z6412,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,(R (R Z4392 u23 23) u103 103)⟩,⟨⟨Z495,(R (R Z5540 u23 23) u32 32),Z495,Z495⟩,⟨Z1818,(R Z6861 u123 123),Z1818,Z1818⟩,Z3011,(R Z4708 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u8 Z2037 8),Z3563,(R Z5173 u112 112)⟩,⟨⟨Z1190,(R Z5988 u92 92),Z1190,Z1190⟩,(R u45 Z2331 45),Z3874,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5351 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,Z6088,Z1322,Z1322⟩,(R u45 Z2386 45),(R Z4148 u32 32)⟩,⟨⟨Z283,(R (R Z5458 u22 22) u32 32),Z283,Z283⟩,⟨(R u29 Z1569 29),Z6540,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2731,(R Z4516 u32 32)⟩,⟨⟨Z555,(R (R Z5579 u23 23) u112 112),Z555,Z555⟩,⟨(R u108 Z1855 108),Z7531,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z3233 u64 64),(R (R Z5091 u22 22) u32 32)⟩,⟨⟨Z932,(R Z5737 u32 32),Z932,Z932⟩,(R u109 Z2128 109),Z3680,(R (R Z5214 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5377 u20 20) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,(R Z6192 u92 92),Z1370,Z1370⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4211 u32 32)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5494 u22 22) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6620 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 Z2792 56),(R Z4552 u32 32)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5624,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1946,(R Z7804 u116 116),Z1946,Z1946⟩,Z3335,(R Z5114 u23 23)⟩,⟨⟨Z985,Z5805,Z985,Z985⟩,(R Z2212 u44 44),Z3759,Z5235⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5417 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1468 29),Z6276,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2523 49),(R (R Z4328 u22 22) u32 32)⟩,⟨⟨(R u65 Z452 65),(R Z5522 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z6768 u92 92),Z1765,Z1765⟩,(R u56 Z2852 56),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z5661 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1987,Z3467,Z5137⟩,⟨⟨(R u93 Z1083 93),(R Z5856 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2313 109),Z3847,Z5284⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5437 u22 22),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1499 93),(R Z6428 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2579 49),(R Z4416 u23 23)⟩,⟨⟨Z505,(R Z5549 u23 23),Z505,Z505⟩,⟨Z1824,(R Z7014 u123 123),Z1824,Z1824⟩,Z3105,(R Z5059 u23 23)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5707,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2044 56),Z3589,Z5181⟩,⟨⟨(R Z1197 u88 88),Z5996,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2335 45),Z3878,(R (R (R Z5322 u20 20) u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5361 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R Z6128 u92 92),Z1330,Z1330⟩,(R u45 Z2396 45),Z4163⟩,⟨⟨Z293,(R (R Z5468 u22 22) u112 112),Z293,Z293⟩,⟨(R u93 Z1583 93),(R Z6560 u122 122),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2769,(R (R Z4524 u32 32) u103 103)⟩,⟨⟨(R Z559 u76 76),(R Z5593 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1871,(R Z7544 u123 123),Z1871,Z1871⟩,(R u128 (R u124 Z3291 124) 128),(R Z5096 u22 22)⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5745 u32 32) u112 112),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,Z2156,Z3710,(R Z5220 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5383 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,(R Z6212 u116 116),Z1383,Z1383⟩,(R u113 Z2509 113),(R Z4235 u112 112)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5502 u22 22) u112 112),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6664 u116 116) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2828,Z4564⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5636,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1963,(R (R Z7815 u122 122) u123 123),Z1963,Z1963⟩,Z3434,(R Z5119 u103 103)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5818 u103 103) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R Z2241 u123 123),Z3763,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5422 u22 22) u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1483 29),Z6352,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2528 49),(R (R Z4349 u22 22) u112 112)⟩,⟨⟨Z465,(R (R Z5527 u23 23) u112 112),Z465,Z465⟩,⟨Z1788,(R Z6831 u92 92),Z1788,Z1788⟩,(R u49 Z2895 49),(R Z4656 u112 112)⟩,⟨⟨(R u80 Z756 80),(R Z5675 u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,Z1999,Z3495,(R Z5147 u32 32)⟩,⟨⟨(R Z1142 u88 88),Z5886,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2319 109),Z3852,(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5443 u22 22) u32 32),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1527 93),(R Z6444 u123 123),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2590 49),(R Z4428 u32 32)⟩,⟨⟨(R Z509 u76 76),(R Z5557 u23 23),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1831,(R Z7120 u92 92),Z1831,Z1831⟩,(R u109 (R u93 Z3147 93) 109),Z5066⟩,⟨⟨Z883,(R (R Z5717 u32 32) u103 103),Z883,Z883⟩,(R u8 Z2048 8),Z3632,Z5192⟩,⟨⟨Z1254,Z6016,Z1254,Z1254⟩,(R u45 Z2339 45),Z3882,(R (R Z5328 u20 20) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5338 u20 20) u23 23),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1292 93),Z6040,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2364 109),Z4123⟩,⟨⟨Z247,(R (R Z5449 u22 22) u112 112),Z247,Z247⟩,⟨(R u93 Z1532 93),(R (R Z6512 u92 92) u116 116),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2626 u116 116) u123 123),Z4464⟩,⟨⟨(R u12 Z519 12),(R (R Z5564 u23 23) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1844 u44 44),(R (R Z7242 u92 92) u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z3180 u64 64),(R Z5081 u20 20)⟩,⟨⟨Z921,(R Z5724 u32 32),Z921,Z921⟩,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z3649,(R (R Z5203 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5368 u20 20) u32 32) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1356 u92 92) u122 122),Z6152,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u109 Z2424 109),Z4187⟩,⟨⟨(R u8 Z302 8),(R (R (R Z5483 u22 22) u103 103) u112 112),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1594 93),Z6588,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2780,(R (R Z4534 u32 32) u112 112)⟩,⟨⟨Z564,(R Z5601 u32 32),Z564,Z564⟩,⟨(R Z1920 u103 103),(R (R Z7710 u92 92) u123 123),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3318,(R Z5103 u23 23)⟩,⟨⟨Z968,(R (R Z5763 u103 103) u112 112),Z968,Z968⟩,(R u108 Z2177 108),Z3724,(R Z5226 u23 23)⟩⟩,⟨⟨⟨Z88,(R (R Z5395 u20 20) u103 103),Z88,Z88⟩,⟨(R (R Z1408 u92 92) u123 123),Z6240,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,(R u113 Z2514 113),(R (R Z4272 u20 20) u32 32)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5513 u23 23) u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1736,(R Z6696 u123 123),Z1736,Z1736⟩,(R (R Z2838 u103 103) u120 120),(R Z4602 u112 112)⟩,⟨⟨(R Z693 u16 16),(R Z5645 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1972,Z3456,Z5128⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R Z5830 u103 103) u112 112),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R (R u108 (R Z2290 u76 76) 108) u112 112),Z3774,Z5256⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5429 u22 22) u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1490 93),(R Z6392 u122 122),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2554 113),(R (R Z4378 u23 23) u32 32)⟩,⟨⟨Z478,(R (R Z5535 u23 23) u32 32),Z478,Z478⟩,⟨(R Z1814 u103 103),(R Z6850 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2964,(R Z4703 u112 112)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z5686 u103 103),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,Z2032,Z3505,Z5164⟩,⟨⟨(R Z1147 u88 88),Z5964,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2328 109),Z3866,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5343 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z6072,Z1307,Z1307⟩,(R u45 Z2383 45),Z4144⟩,⟨⟨(R u8 Z262 8),(R (R Z5455 u22 22) u32 32),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1536 93),(R (R Z6528 u92 92) u123 123),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2713 113),Z4508⟩,⟨⟨Z550,(R (R Z5572 u23 23) u112 112),Z550,Z550⟩,⟨(R u108 Z1849 108),Z7493,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z3209 u122 122),(R (R Z5088 u22 22) u23 23)⟩,⟨⟨Z926,(R (R Z5730 u32 32) u103 103),Z926,Z926⟩,Z2107,Z3672,(R (R Z5211 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5374 u20 20) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,Z6172,Z1360,Z1360⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z4200 u23 23)⟩,⟨⟨Z343,(R (R Z5489 u22 22) u112 112),Z343,Z343⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6608 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2785,(R Z4547 u32 32)⟩,⟨⟨(R u12 Z579 12),(R Z5612 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1940,Z7744,Z1940,Z1940⟩,Z3328,(R Z5109 u23 23)⟩,⟨⟨Z972,(R Z5795 u103 103),Z972,Z972⟩,Z2203,Z3741,(R (R Z5230 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5407 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1412 u123 123),Z6260,(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u113 Z2518 113),(R (R Z4313 u22 22) u23 23)⟩,⟨⟨(R u65 Z440 65),(R Z5519 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1760,(R Z6737 u92 92),Z1760,Z1760⟩,(R u56 Z2846 56),(R Z4627 u103 103)⟩,⟨⟨(R u80 Z712 80),(R (R Z5655 u32 32) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1976,Z3463,Z5132⟩,⟨⟨(R u93 Z1076 93),(R Z5846 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2302 45),Z3830,Z5279⟩⟩,⟨⟨⟨Z177,(R Z5434 u22 22),Z177,Z177⟩,⟨(R u93 Z1495 93),Z6416,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2576 49),(R Z4400 u23 23)⟩,⟨⟨Z502,(R (R Z5541 u23 23) u32 32),Z502,Z502⟩,⟨Z1819,Z6893,Z1819,Z1819⟩,Z3018,Z4731⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5697,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u56 Z2038 56),Z3566,Z5176⟩,⟨⟨Z1193,Z5989,Z1193,Z1193⟩,(R u45 Z2332 45),Z3875,(R (R Z5314 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5353 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,(R Z6092 u122 122),Z1323,Z1323⟩,(R u45 Z2393 45),Z4151⟩,⟨⟨Z290,(R (R (R Z5459 u22 22) u32 32) u112 112),Z290,Z290⟩,⟨(R u93 Z1580 93),(R Z6548 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2734,(R Z4519 u32 32)⟩,⟨⟨Z556,(R (R Z5580 u23 23) u112 112),Z556,Z556⟩,⟨(R u108 Z1859 108),(R Z7540 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3234 u64 64),(R Z5093 u22 22)⟩,⟨⟨Z933,(R (R Z5738 u32 32) u112 112),Z933,Z933⟩,Z2133,Z3684,(R Z5215 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5380 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1378,Z6196,Z1378,Z1378⟩,(R u49 Z2505 49),Z4219⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5497 u22 22),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6624 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 Z2793 56),Z4556⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5627 u103 103) u112 112),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1948,(R (R Z7805 u116 116) u122 122),Z1948,Z1948⟩,Z3337,Z5115⟩,⟨⟨Z986,Z5806,Z986,Z986⟩,(R u108 Z2219 108),Z3760,(R Z5236 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5418 u22 22) u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1471 29),Z6280,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2524 49),(R Z4336 u22 22)⟩,⟨⟨Z455,(R Z5523 u23 23),Z455,Z455⟩,⟨Z1770,Z6771,Z1770,Z1770⟩,(R u56 (R u24 Z2853 24) 56),(R Z4643 u103 103)⟩,⟨⟨(R Z747 u16 16),(R Z5662 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1990,Z3488,(R Z5139 u32 32)⟩,⟨⟨Z1128,Z5862,Z1128,Z1128⟩,(R u109 Z2314 109),Z3848,(R (R Z5287 u103 103) u112 112)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5438 u22 22) u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1506 29),Z6432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2586 49),(R Z4420 u23 23)⟩,⟨⟨(R Z506 u76 76),(R Z5552 u23 23),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1825,Z7045,Z1825,Z1825⟩,(R u45 (R u29 Z3115 29) 45),Z5060⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5708 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u8 Z2045 8),Z3591,Z5182⟩,⟨⟨(R Z1198 u88 88),Z6000,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2336 45),Z3879,(R (R Z5325 u20 20) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5362 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,Z6132,Z1341,Z1341⟩,(R u45 Z2397 45),(R Z4171 u112 112)⟩,⟨⟨(R Z294 u72 72),(R (R Z5473 u22 22) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1590 93),(R Z6564 u123 123),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2770,(R Z4526 u32 32)⟩,⟨⟨(R Z560 u76 76),Z5596,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u45 Z1873 45),Z7597,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u128 Z3294 128),(R (R Z5097 u22 22) u112 112)⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z5746 u32 32) u112 112),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,(R Z2157 u44 44),Z3716,(R Z5221 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5385 u20 20) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,Z6216,Z1386,Z1386⟩,(R u113 Z2510 113),(R Z4236 u112 112)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5508 u22 22),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1712,(R (R Z6668 u116 116) u123 123),Z1712,Z1712⟩,Z2831,(R Z4571 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5637,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1965,Z3451,Z5121⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z5821 u103 103),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,(R u108 Z2270 108),Z3765,Z5245⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5423 u22 22) u23 23) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1485 93),(R Z6360 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2529 49),(R (R Z4350 u22 22) u112 112)⟩,⟨⟨(R u12 Z471 12),(R Z5530 u23 23),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1789,Z6839,Z1789,Z1789⟩,(R u113 Z2939 113),Z4671⟩,⟨⟨(R u80 Z758 80),Z5678,(R u80 Z758 80),(R u80 Z758 80)⟩,Z2001,Z3496,(R Z5152 u112 112)⟩,⟨⟨(R Z1143 u88 88),Z5890,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2320 109),Z3854,Z5296⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5445 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1528 93),(R Z6496 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2591 49),Z4436⟩,⟨⟨(R Z511 u76 76),(R Z5558 u23 23),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1834,(R Z7150 u123 123),Z1834,Z1834⟩,(R u109 (R u93 Z3150 93) 109),Z5071⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z5718 u32 32),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,(R u56 (R u8 Z2050 8) 56),Z3633,(R (R Z5193 u20 20) u22 22)⟩,⟨⟨(R u29 Z1255 29),(R Z6020 u122 122),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2360 109),Z3883,(R (R (R Z5329 u20 20) u23 23) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18665 ok18665)
