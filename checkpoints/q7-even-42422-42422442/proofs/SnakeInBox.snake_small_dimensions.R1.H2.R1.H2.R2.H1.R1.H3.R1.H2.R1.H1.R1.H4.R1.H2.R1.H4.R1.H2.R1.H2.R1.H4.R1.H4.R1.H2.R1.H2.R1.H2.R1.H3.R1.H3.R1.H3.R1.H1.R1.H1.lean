import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 100067236438150) (lf 139648178307096) (lf 100067236438150) (lf 100067236438150)) (node (lf 11953940565910847266820) (lf 747687708499165220) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 101165136543766) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 12349300792) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 101166881374256) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657363) (lf 3441021) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796951) (lf 7822239241346715402292) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 9445831952908610863174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462601) (lf 100067101294636) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1130512367516958732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 114358605185036) (lf 6510321741) (lf 6510321741)) (lf 1153056760913526968))) (node (node (node (lf 2483101701) (lf 3473693) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 100066027552796) (lf 59926403964965) (lf 59926403964965)) (node (lf 56630687899719) (lf 1130534359360454692) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 7305658340891777351716) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 3391829) (lf 24740957888523) (lf 24740957888523)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793800333) (lf 1071964473856475204) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182190) (lf 127555160834096) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 8855446067257749012544) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 7231871349203642138632) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 135255768875116) (lf 16577896691) (lf 16577896691))) (node (node (lf 4093878293) (lf 139649654702126) (lf 4093878293) (lf 4093878293)) (node (lf 12684992669) (lf 738675560569667598) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 108861181181966) (lf 8523620447) (lf 8523620447)) (lf 70927023792239))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 1044926383417786406) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 9445624768634053771300) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089971177462849682) (lf 139651399532616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16040681671) (lf 1130538759688732742) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 9445669815625443835960) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 109961632350236) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 1130504670667014152) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116164759) (lf 8707745983091911983112) (lf 135804116164759) (lf 135804116164759)) (lf 1103514964915290292)) (node (node (lf 999903581552459918) (lf 109964048269376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 1071941932995690510) (lf 17114341567) (lf 17114341567)) (node (lf 8657838161) (lf 8560081965106489327636) (lf 8657838161) (lf 8657838161)) (lf 70927023743041))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 7527055295275178770462) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 11812429872) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 8560172046994641551398) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 15973179502) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084153425) (lf 135253084520516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7896026202252887867526) (lf 131951999451166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455200006170) (lf 1153059502443986952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 81373255860236) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 1315106069726666756) (lf 139652204838996) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 141300197695665) (lf 1130533258775068692) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 135249863294996) (lf 1990885) (lf 1990885)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 7379508360984463310872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713432342661) (lf 828752501791981604) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 8707745990788493377558) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3342661) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 105564793733166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 1071957876786708536) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 107763951239216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 7527172400960118521908) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 76974940848136) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347121) (lf 134154378182736) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 16845471756) (lf 532541) (lf 532541)) (node (lf 761941) (lf 140746884644876) (lf 761941) (lf 761941)) (lf 140753864818872))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 123155772080156) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 1153059504323035172) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 8707655926492527198244) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131953275027628) (lf 123157516910646) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707800064226900869260) (lf 1153059506470518852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 135251742343216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957683957892) (lf 112160387203096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 9372026963314640552008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 6789194527430081380360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 135256305746036) (lf 16577880243) (lf 16577880243))) (node (node (lf 846763051944411276) (lf 112162266251316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 828747553117241358) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 127552879132686) (lf 8523603999) (lf 8523603999)) (lf 14093884494345342271550))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 1130534359494672422) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 130852890460196) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215988393071165446) (lf 3342691) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 1044949473161969744) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946225) (lf 134152767569976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171548823) (lf 131951865233436) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 1130512367248523272) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 114358336749576) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69826975031351)) (node (node (lf 6509813789) (lf 131954281152576) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 1130493676355878932) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 101165002326036) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8657838145))) (node (node (node (lf 13355835527) (lf 3277113) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 8855256897381701435422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044945627757707400) (lf 1130533260654116912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 114360350015526) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7822338316140471222316) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 16846323828) (lf 14027432137) (lf 14027432137)) (node (lf 111225344864161882050265136) (lf 9445795923012080205892) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1677910037) (lf 1474612) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 698140415009931276) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 90169349013516) (lf 1827027) (lf 1827027)) (lf 9372058511608756486326)) (node (node (lf 98967590576260) (lf 85772107743256) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620231151792) (lf 738675561106538518) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 133056612319460) (lf 9445804903823055896596) (lf 133056612319460) (lf 133056612319460)) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 7822320290746845429784) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 891802896575283236) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 9445669796933746163734) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114897932) (lf 1130512371275055172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218401956012) (lf 9445615768031868780592) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 7379562420672666271798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 8707529810309797806088) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 9445831958406169002064) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 253979) (lf 98967723868206) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 1071941932861472780) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 7305649321597894688782) (lf 15101305045) (lf 15101305045)) (lf 8658002029))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 7527046286976412385308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503909063) (lf 882796796832153638) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 107763145932836) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3391835) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 14027415751) (lf 16845946950) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735727) (lf 9003056039848619868208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 9372026965513663807564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 8707655911099364409352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679253) (lf 9445831973799331790956) (lf 7852679253) (lf 7852679253))) (node (node (lf 8117414155484147122316) (lf 139650057355316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1130512367651176462) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 8707908115977032499214) (lf 15101321375) (lf 15101321375)) (lf 9445881521099733975230))) (node (node (node (lf 1543626759) (lf 3178801) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 131951999451166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 1153012774474874918) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 8707908128071660404772) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480971) (lf 3309929) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 131956428636256) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071971074081079438) (lf 1130534362313244752) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 70926084202545) (lf 108864805060676) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 100615985488019) (lf 95668115193886) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 16845438984) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 130851011411976) (lf 761931) (lf 761931)) (lf 16577880279)) (node (node (lf 4362313753) (lf 131954818023496) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 882790749048438804) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 108861583835156) (lf 140752589668560) (lf 140752589668560)) (lf 141304358904001))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 9371810767442782191646) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996939) (lf 1130537658700693552) (lf 5167996939) (lf 5167996939)) (node (lf 7584194667) (lf 129753513033766) (lf 7584194667) (lf 7584194667))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 9372026947921477763116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948553) (lf 17181925504) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 9445669823322025230406) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410071) (lf 1671244) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 1130494775330652172) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 7231952416195958210572) (lf 1728715) (lf 1728715)) (lf 17249001705)) (node (node (lf 1026919682631049348) (lf 100065759117336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 1130511268676403222) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7305658333195195957270) (lf 7047258181) (lf 7047258181)) (lf 3350935)))) (node (node (node (node (lf 80273610948740) (lf 3277079) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053937981860438154) (lf 86871887822876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026932878649892996) (lf 1044925283906158628) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 134150485868566) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862660497452) (lf 112162266251316) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130306155323589) (lf 16845930564) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574823) (lf 114361021104176) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339626117) (lf 86871619387416) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 9371864829330008408128) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 82472499068936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8892402629997261095088) (lf 135255500439656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269907) (lf 112161863598126) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 1130538755796418572) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 8560081961807954444302) (lf 14832803997) (lf 14832803997)) (lf 1711438234930348092))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8855220867485170778140) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 936839992360697894) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8707755005684329529380) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3408225) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 112163608428616) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 1071965573368102982) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 107764488110136) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 95667980976156) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 738675560167014408) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672326) (lf 101164197019656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16443662517)) (node (node (lf 105014031999119) (lf 116560447045686) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 16845488142) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 7305649324896429572116) (lf 2089183) (lf 2089183)) (lf 8658083953))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 891809493645049904) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 9002803832771928522790) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 7527082324569524437036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 15570526312) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 127556503011396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782210711) (lf 109961766567966) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 1071941932593037320) (lf 499763) (lf 499763)) (node (lf 680011) (lf 8707908112678497615880) (lf 680011) (lf 680011)) (lf 17114783927)) (node (node (lf 1297089473536032792) (lf 131955086458956) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575985) (lf 936833944576983060) (lf 8657575985) (lf 8657575985)) (node (lf 876647) (lf 9002947938064399990804) (lf 876647) (lf 876647)) (lf 17248821441))) (node (node (node (lf 1188989884648439812) (lf 3408193) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 9372026940224896368670) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 882806692436803640) (lf 1925323) (lf 1925323)) (node (lf 7584194605) (lf 140748629475366) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 8855301942174068244526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 1130537662458789992) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 135253218738246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 1966192) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 1130504670935449612) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 8560172032700990390284) (lf 1663131) (lf 1663131)) (lf 17248985273)) (node (node (lf 1324114369164140550) (lf 116558433779736) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 46734412128261) (lf 16845553686) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 8707655918795945803798) (lf 7315693605) (lf 7315693605)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 6641602569237720039448) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953940565911115702276) (lf 1130494776941264932) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 8560117995003019984918) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3195205) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 112161729380396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 16845832248) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 8560118009296671146032) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 3473789) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930775) (lf 8855256909476329340980) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430150867) (lf 1108016358136594459) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 127557308317776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 105564659515436) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 936833944040112140) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 8560226075896518934540) (lf 794717) (lf 794717)) (lf 140753999134904))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468229558448218118) (lf 1130537657895387172) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449927751) (lf 91270471270436) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 129754184122416) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 9372026958916594040896) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 7305658325498614562824) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 140753327095916) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 100067638165556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 1130493675953225742) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338079) (lf 9445624756539425865742) (lf 6510338079) (lf 6510338079)) (lf 14093889002893308969022))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 7822338307344378200092) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 1130531060959739942) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3228003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 1153059506604736582) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 127555697705016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879251) (lf 112160655638556) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 882790748243132424) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 8781532959386884407304) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 8191210140077751713934) (lf 112163071557696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1130534357884059662) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450695248) (lf 8707655917696434176020) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70927023611969))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 8855220868584682405918) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 16845766704) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742795) (lf 9445615762534310641702) (lf 7315742795) (lf 7315742795))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 7822320301741961707564) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791060552) (lf 16846274670) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926084153393) (lf 140750642741316) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7896026205551489900678) (lf 139648580960286) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 698136016963354636) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 8707529812508821061644) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 1315106070263537668) (lf 131956428636256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 869299194305118384) (lf 1071941933398343700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 140747421515796) (lf 1925351) (lf 1925351)) (lf 3195139)))) (node (node (node (node (lf 1161938600137375748) (lf 3162383) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 1130504672546062372) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 108861718052886) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803497552822404) (lf 3162439) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 1130534360702631992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152652) (lf 8560172052492199690288) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7822320306140008218676) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9445372551661757775880) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 135253889826896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101165338640520) (lf 123156845821996) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 1044920335097200652) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 9445795892225754628108) (lf 761933) (lf 761933)) (lf 2089211))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 131951865233436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512007) (lf 792724804284579878) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 7305739405685070168100) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3424599) (lf 95118293049483) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 131953610063926) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898132620) (lf 936857584546742342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 140749300564016) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 8855392030659290234956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 7231916385199915925512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16309182643) (lf 140753863966836) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 882790748645785614) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 129751902421006) (lf 15101321431) (lf 15101321431)) (lf 141304358953199))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 95668115193886) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 1130537658029604902) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 134151425392676) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1215997189164187654) (lf 3178857) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 131955623329876) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845455) (lf 1130531063778312272) (lf 16040845455) (lf 16040845455)) (node (lf 70926084202601) (lf 135252279214136) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615582834823) (lf 139648446742556) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 936833943771676680) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 8707800026287440527368) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 65427854778423)) (node (node (lf 4362330137) (lf 139650862661696) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 792718756500865044) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 8707691946493453205524) (lf 123709958095056) (lf 123709958095056)) (lf 17249067249))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 9371765731446508404766) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747592) (lf 1071953478740197424) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 8560226090190170095654) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 16846340214) (lf 15101206733) (lf 15101206733)) (node (lf 111225898279995991998988336) (lf 9445804930211334963268) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13745439023113) (lf 1490998) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 738675560435449868) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 7674638245168773726220) (lf 1827019) (lf 1827019)) (lf 17249001717)) (node (node (lf 125356406571173) (lf 6641530511643681980440) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231119024) (lf 747682760361295894) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 9445831925420820168724) (lf 1876069) (lf 1876069)) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 9371864807339775852568) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 1130512369127571492) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 127553416003606) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 936856485035114564) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 108863462883376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 6124994647185017716744) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 129757942218856) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 221203) (lf 100067235512366) (lf 221203) (lf 221203)) (node (lf 499757) (lf 1130534357749841932) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 90169483231246) (lf 15101305037) (lf 15101305037)) (lf 8657936445))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 8855211860285916020764) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430036103) (lf 1130511269750145062) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3473755) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 16040730827) (lf 1044943975603830854) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 9076843016143592292400) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447000599) (lf 86871887822876) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 9002803816279254106120) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852433461) (lf 9445831974898843418734) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 936833944174329870) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 6789077440436839301140) (lf 1827031) (lf 1827031)) (lf 9445881521099197104318))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 6420241643651337650206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 1130504673351368752) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 9445795905419894161444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 3342697) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159822) (lf 1130537660848177232) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856716849) (lf 114362363281476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 1044920334828765192) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 134149546344456) (lf 761883) (lf 761883)) (lf 16577880247)) (node (node (lf 6509797401) (lf 139651399532616) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 1130511268542185492) (lf 4362543153) (lf 4362543153)) (node (lf 140752589652176) (lf 9445624759837960749076) (lf 140752589652176) (lf 140752589652176)) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 8855355976573503766558) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 1107982275759226928) (lf 1679563) (lf 1679563)) (node (lf 62129722712141) (lf 130853024677926) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1220629) (lf 3342711) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7084369475098456277038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16175079633) (lf 1130533264412213352) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 127556637229126) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 1736788) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 792718755963994124) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403)) (lf 17249001657)) (node (node (lf 1324087980348203014) (lf 105563317338136) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 42336097181701) (lf 891797948437413910) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 91269531746326) (lf 7047258149) (lf 7047258149)) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3326231) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404100) (lf 1130531060825522212) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 135249997512726) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154990) (lf 116560312827956) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 114912724033677) (lf 1044942876092203076) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574767) (lf 8560226095687728234544) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 1245208) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 8855392024062220468288) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509764628) (lf 8707538817509052563464) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445818464107209818288) (lf 140753058660456) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269899) (lf 116559910174766) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1130484879860072462) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 8707655914397899292686) (lf 14832738461) (lf 14832738461)) (lf 1711438234393477180))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 9371729701549977747484) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 1130517866820010022) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8781541981979301953572) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3490145) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 1130534361642156102) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 1130493675550572552) (lf 35737953542169) (lf 35737953542169)) (node (lf 12617996332616565440534) (lf 8707691939896383438856) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16443547861)) (node (node (lf 855771350710796430) (lf 123157516910646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 1044920335231418382) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975)) (lf 8658083937))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 8855211861385427648542) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 1130512369932877872) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 101166210285606) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 16846225512) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186193) (lf 129755526299716) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6715326495144419672198) (lf 112160789856286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 1130534357481406472) (lf 499755) (lf 499755)) (node (lf 679963) (lf 9445795890026731372552) (lf 679963) (lf 679963)) (lf 16577781975)) (node (node (lf 1351717) (lf 139651667968076) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 10403086356) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1594336947366314084) (lf 9445669795834234535956) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141303419248833))) (node (node (node (lf 9740205143286557491204) (lf 3473729) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 1130511270958104632) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 8707908129171172032550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9371810776238875213870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 1108013062084804712) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 140750776959046) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410057) (lf 2080894) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 882790748511567884) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 8707745985290935238668) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16443580601)) (node (node (lf 10847144912193109417990) (lf 117657945423896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565911115726917) (lf 1044920335768289302) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852564549) (lf 8781442895090918227990) (lf 7852564549) (lf 7852564549)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 7084324427007554584600) (lf 126455515504774) (lf 126455515504774)) (node (lf 117111747322053) (lf 792723704772952100) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8707691947592964833302) (lf 15638241477) (lf 15638241477))) (node (node (lf 83572078723204) (lf 3227973) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781442908838841073806) (lf 116559775957036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 1130531062167699512) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 8707691961886615994416) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 9371765743541136310324) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1130538762373087342) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856689) (lf 129756331606096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84122707067016) (lf 109962706092076) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 1130517865075179532) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 127552744914956) (lf 6510321693) (lf 6510321693)) (lf 135256306679992))) (node (node (node (lf 1409392645) (lf 3522845) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 112160655638556) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504451858438) (lf 1130538757407031332) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927719) (lf 7305703376888051138596) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652997285959254020) (lf 3490133) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 1130537660042870852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 130853695766576) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957885309074) (lf 105563317338136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 7822338331533634011208) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 91268592222216) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 134156391448686) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 747682759824424974) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 114358739402766) (lf 8523604055) (lf 8523604055)) (lf 14093889002893308837950))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 8855355975473992138780) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 1130533259983028262) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 127554355527716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3260771) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 123158993305676) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681615) (lf 13959913552) (lf 16040681615) (lf 16040681615)) (node (lf 70926084202605) (lf 129754720993336) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87421443301511) (lf 116558702215196) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 1130511267736879112) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 108860778528776) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69826975260759)) (node (node (lf 2080612377) (lf 116561118134336) (lf 2080612377) (lf 2080612377)) (node (lf 12819292319) (lf 1130485979774369812) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 7231952420594004721684) (lf 141302345490641) (lf 141302345490641)) (lf 8657969249))) (node (node (node (lf 10134610055) (lf 3178809) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 9371729702649489375262) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 1044931880975925296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 108862791794726) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 8855337969871575646252) (lf 134702322573461) (lf 134702322573461)) (node (lf 1513271052884082760) (lf 16375513115) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129454063665) (lf 9076843027138708570180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 1409068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 698139315498287116) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 82472767504396) (lf 2056413) (lf 2056413)) (lf 140204310323415)) (node (node (lf 99517413499013) (lf 139653010145376) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 1130537656821645332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 8707908119275567382548) (lf 1990887) (lf 1990887)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 8855301930079440338968) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 882795697320525860) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 9445624760937472376854) (lf 15906676901) (lf 15906676901))) (node (node (lf 109961364447366) (lf 3211591) (lf 109961364447366) (lf 109961364447366)) (node (lf 1450033) (lf 112161863598126) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1130537659237564472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152620) (lf 8707746005082144538672) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 8855355988668131672116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 6789068426640514777096) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314385) (lf 140751448047696) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338624136) (lf 131952938975276) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074909) (lf 1130531059214909452) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 6789077437138304417806) (lf 6241755165) (lf 6241755165)) (lf 2056435))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 139648446742556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 1130500274633703462) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 101166076067876) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3490135) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281685166) (lf 109964048269376) (lf 131954281685166) (lf 131954281685166)) (node (lf 8707854107422429315212) (lf 1130517868967493702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 8707908134668730171440) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9371900864724097204300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 7674638242969750470664) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 8781713156148537688168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873428) (lf 123157382692916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 1130511268139532302) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (lf 9445881521099734106334))) (node (node (node (lf 2617319431) (lf 3457325) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 100066161770526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1107976778201088038) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551800392) (lf 135250937036836) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1215997190170861574) (lf 3211625) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159878) (lf 1130533262801600592) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856913489) (lf 140749837434936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879239) (lf 1294366) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 1130517864806744072) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 127552476479496) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 13798700558169410289718)) (node (node (lf 6509813785) (lf 112163608428616) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 1130500273425743892) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 107762072190996) (lf 140752589668572) (lf 140752589668572)) (lf 17249067233))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 7896071241543333707806) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249731208) (lf 1130534360165761072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 9445669805729839185958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948557) (lf 17180917787) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 114362497499206) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759301653) (lf 1572928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 1130493675819008012) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 96766418878476) (lf 2056415) (lf 2056415)) (lf 16577896681)) (node (node (lf 125355869642884) (lf 7379400274593406222360) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620096901296) (lf 792718756635082774) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 7305649325995941199894) (lf 7315726437) (lf 7315726437)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9371909843336049639448) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 11007123492) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9003074085041038983332) (lf 129752439291926) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1130517868833275972) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994217999302828) (lf 9002902917461288992816) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879364) (lf 6789077433839769534472) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014928) (lf 130857453863016) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286299) (lf 105564793733166) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 1098963530625744908) (lf 499741) (lf 499741)) (node (lf 15101304989) (lf 91268994875406) (lf 15101304989) (lf 15101304989)) (lf 1711438234930479196))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 6715398554930970476572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503777927) (lf 891803996086911014) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (node (lf 14027415695) (lf 1130531063107223622) (lf 14027415695) (lf 14027415695)) (node (lf 17114718443) (lf 9003074054247129382960) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 1277980) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 1130480481410842632) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 9445525674049088651272) (lf 1761367) (lf 1761367)) (lf 13724904574675183108148)) (node (node (lf 2080563215) (lf 109963377180726) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 1130517865209397262) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 82473304375316) (lf 17114587351) (lf 17114587351)) (lf 9408965512754617893054))) (node (node (node (lf 4764852231) (lf 3244337) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 6715389548831227346974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 882802294390292528) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 96768163708966) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 3195245) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 139654083887216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065127054) (lf 1130538760359821392) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926084186217) (lf 8560226106682844512324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 1130531058946473992) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 135249057988616) (lf 778315) (lf 778315)) (lf 17114783975)) (node (node (lf 6510092317) (lf 116561923440716) (lf 6510092317) (lf 6510092317)) (node (lf 70922862534705) (lf 891797948303196180) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 114359142055956) (lf 843877) (lf 843877)) (lf 17248952545))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131404458762415) (lf 9371864810638310735902) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 1130538758212337712) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 134151559610406) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 7822239238048180518958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 1071984265065775208) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363561) (lf 129755660517446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 1753174) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 1130500272888872972) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 8707691942095406694412) (lf 1728667) (lf 1728667)) (lf 16577798329)) (node (node (lf 1324114369164197927) (lf 109961363914776) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 46734143692805) (lf 1130512368188047382) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 96767089967126) (lf 7852630117) (lf 7852630117)) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 95667980976156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276964839556) (lf 1130533259848810532) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274567) (lf 140747555733526) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154988) (lf 117659824472116) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130306155323533) (lf 1130531062973005892) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573222) (lf 8707800048277673082928) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 8855401031261475225664) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 9445408580458776805384) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818463007429755056) (lf 130857722298476) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 698140415144149006) (lf 12685058221) (lf 12685058221)) (node (lf 1008927826794610844) (lf 107761669537806) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 1711431637323710524))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 7379508363183486566428) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 11141341222) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 9002902910864219226148) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3514795) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 117661166649416) (lf 16308953267) (lf 16308953267)) (node (lf 14966988943) (lf 1098987171132375110) (lf 14966988943) (lf 14966988943)) (node (lf 17114718383) (lf 114361557975096) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 1130494775062216712) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12618104422856248672278) (lf 107761266884616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547829)) (node (node (lf 999886538786652302) (lf 131953610063926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1130531059349127182) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 91269397528596) (lf 17114587295) (lf 17114587295)) (lf 8658083905))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 9371720695450234617886) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 936845489918836784) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 9445561719338782097446) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3244399) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 7527136367765052981292) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 15838961772) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186161) (lf 130855037943876) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7895918115861830975622) (lf 116558836432926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 1130537656016338952) (lf 516139) (lf 516139)) (node (lf 12765570287955020955674) (lf 9445804897225986129928) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 16577781943)) (node (node (lf 1315079681447600132) (lf 123159530176596) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 141300197744817) (lf 16845537300) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 1157564758318907584))) (node (node (node (lf 1188989885655097350) (lf 3522881) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131404458746023) (lf 98967589650476) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 891813891691561016) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7305739412282139934768) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9371900848231422787630) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 1130538761970434152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363505) (lf 9445795924111591833670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122774184073) (lf 95669054717996) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 17248886969)) (node (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 1130531059885998102) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564517) (lf 7305739397988488773654) (lf 7852564517) (lf 7852564517)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 90119) (lf 90119)) (node (lf 126456052375686) (lf 7822194189957278826520) (lf 126456052375686) (lf 126456052375686)) (node (lf 125907840344261) (lf 1130500274499485732) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 107762206408726) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 3293509) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651726) (lf 100067235512366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 1130533261190987832) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 7674728336952530599984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7527136372163099492404) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1153059509825962102) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 130855843250256) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165338640532) (lf 112161729380396) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 10403020812) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 129751768203276) (lf 6241820749) (lf 6241820749)) (lf 140753999036600))) (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 116558702215196) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052551) (lf 1153011674963247140) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 96768029491236) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 3359063) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105564995961004) (lf 109963377180726) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 1130538759554515012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 134152230699056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 8855355999663247949896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9445480638052814864392) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 140753461313646) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 109963242962996) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 792718756098211854) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 9445669792535699652622) (lf 6376054815) (lf 6376054815)) (lf 14093889002892771967038))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 8855401011470265925660) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1071947981182058534) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800420) (lf 129753378816036) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579221) (lf 131955086458956) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966907023) (lf 16846028880) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946257) (lf 130854232637496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985504407) (lf 123155772080156) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 891797947497889800) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 9445624753240890982408) (lf 999917328870719638) (lf 999917328870719638)) (lf 65428660084791)) (node (node (lf 4362330141) (lf 123158187999296) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 738675560972320788) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 7674674278363839266836) (lf 141302345474257) (lf 141302345474257)) (lf 8657969217))) (node (node (node (lf 11208351879) (lf 3211577) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 7084369466302363254814) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1130531061630828592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 9445624769733565399078) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 9371846803936382615596) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513271053890756680) (lf 16375832692) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926083956785) (lf 9003074065242245660740) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1253401) (lf 1425454) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 1130484879725854732) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 7305649320498383061004) (lf 1810587) (lf 1810587)) (lf 140204310192311)) (node (node (lf 125906229502117) (lf 139654083887216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 1130538756333289492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 9445795896623801139220) (lf 1990891) (lf 1990891)) (lf 3227907)))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 9371810764144247308312) (lf 11745468587) (lf 11745468587)) (node (lf 125907571875973) (lf 1130511269615927332) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845))) (node (node (lf 109961364447364) (lf 3227975) (lf 109961364447364) (lf 109961364447364)) (node (lf 35737416622125) (lf 131953073193006) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 891820488761327684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 9002893910262034235440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 9371864822732938641460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639890) (lf 81372987424776) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419314353) (lf 8707908152260916215888) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 237595) (lf 139649520484396) (lf 237595) (lf 237595)) (node (lf 499765) (lf 1130533258238197772) (lf 499765) (lf 499765)) (node (lf 761885) (lf 6125057700878335901710) (lf 761885) (lf 761885)) (lf 2056427))) (node (node (node (lf 4630814725) (lf 3244321) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 7379472334386467536924) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 118210990497927) (lf 1130504672680280102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3359067) (lf 112711552835723) (lf 112711552835723)) (node (lf 131954281685164) (lf 112163071557696) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898083468) (lf 13288824902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 8781695110963702595632) (lf 17114734831) (lf 17114734831))) (node (node (lf 17044108140563) (lf 131951596797976) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 9371909871923351961676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 96766150443016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 9003074085033454960744) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 131953475846196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 891797947900542990) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 140747018862606) (lf 17114603743) (lf 17114603743)) (lf 9445881521099734106302))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 123155906297886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 1130538757541249062) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551784008) (lf 140748495257636) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96217938911371) (lf 3228009) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 131955757547606) (lf 64325255864357) (lf 64325255864357)) (node (lf 999913480043151502) (lf 1071971070926241872) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913457) (lf 9445795916415010439224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782161559) (lf 94568603549726) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 10402988040) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 129751499767816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783987)) (node (node (lf 6510092319) (lf 117661166649416) (lf 6510092319) (lf 6510092319)) (node (lf 9371810785588483047582) (lf 1130504671472320532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564942032) (lf 8560172037099036901396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249067201))) (node (node (node (lf 13356032135) (lf 3473723) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155303) (lf 8855301933377975222302) (lf 105015240155303) (lf 105015240155303)) (node (lf 7181279307) (lf 1098975076504469552) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3162487) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 8855392013067104190508) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 17181139072) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 8707800060372300988486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 1638472) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 747682759690207244) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 8707655913298387664908) (lf 1826971) (lf 1826971)) (lf 16577896633)) (node (node (lf 125356406513796) (lf 98966247473176) (lf 125356406513796) (lf 125356406513796)) (node (lf 1613893) (lf 882790749182656534) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 90170020102166) (lf 7852597349) (lf 7852597349)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 9372026936926361485336) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965060) (lf 16845668388) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 130851950936086) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161333678124) (lf 109963242962996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510062301381) (lf 13154607172) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 9445624775231123537968) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 85772107743256) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 7822338327135587500096) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879316) (lf 7305586267904576503816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107210014896) (lf 134155988795496) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302683) (lf 109962840309806) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 1107970729880502284) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 96766553096206) (lf 14832804045) (lf 14832804045)) (lf 1711438234930479164))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 7527055294175667142684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575462789254) (lf 1130512369261789222) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 8560181053094384680996) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 14966988999) (lf 1130533262130511942) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 9445795912016963928112) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 94568469331996) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 698136016694919176) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 7231952413996934955016) (lf 65426780905495) (lf 65426780905495)) (lf 16443662549)) (node (node (lf 86441664369572064459407374) (lf 112162400469046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 10403037198) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 8707538824106122330132) (lf 14967038111) (lf 14967038111)) (lf 2105473))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 7084324430306089467934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614601) (lf 1130511270421233712) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 8560081975002093977638) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3244397) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 7084360466799689891884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978770662473870) (lf 1153059507275825232) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 8707800059272789360708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 1130533257969762312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778267) (lf 140746616209416) (lf 778267) (lf 778267)) (lf 17114783959)) (node (node (lf 6510092313) (lf 123158993305676) (lf 6510092313) (lf 6510092313)) (node (lf 8657575993) (lf 1130512368053829652) (lf 8657575993) (lf 8657575993)) (node (lf 876645) (lf 8560226080294565445652) (lf 876645) (lf 876645)) (lf 17248952513))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 9371909846634584522782) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 1153018272033013808) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 135251071254566) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 7527136368864564609070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 1130534363923857512) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 134153707094086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 1835104) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 828747552983023628) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 107761535320076) (lf 2056395) (lf 2056395)) (lf 17248985321)) (node (node (lf 1324114368627269638) (lf 112160387203096) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 55531042086981) (lf 936833944711200790) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 8560081966206000955414) (lf 7315693637) (lf 7315693637)) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 98966515908636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 1071946881670430756) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8781695096670051434518) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 123157382692916) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 1130533261996294212) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 9445669811227397324848) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136283269) (lf 95667712540696) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 9371909865326282195008) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 90169080578056) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946329101) (lf 131953073193006) (lf 1946329101) (lf 1946329101)) (node (lf 12685058205) (lf 1130485979371716622) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 8707745986390446866446) (lf 6510338135) (lf 6510338135)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 7527172387765978988572) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 16845684774) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9076689887159191650340) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3162467) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 131954818023496) (lf 16308920467) (lf 16308920467)) (node (lf 16040730767) (lf 1130537660177088582) (lf 16040730767) (lf 16040730767)) (node (lf 9372026984762366017710) (lf 8560226100085774745656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 1130500272620437512) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 118211661586583) (lf 8560172030501967134728) (lf 118211661586583) (lf 118211661586583)) (lf 16443416757)) (node (node (lf 999903581552459926) (lf 139650191573046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1130533258372415502) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 70927023743073))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 6715398556030482104350) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 1130517867491098672) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 107763280150566) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 8855301941074556616748) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 16846258284) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 134153572876356) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026205551489900690) (lf 123155906297886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 1130538755527983112) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 9445831918823750402056) (lf 1827037) (lf 1827037)) (lf 16577650871)) (node (node (lf 1315106070263595045) (lf 131955623329876) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 106115557171377) (lf 1044920335634071572) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3162371))) (node (node (node (lf 1188989885655097348) (lf 3547567) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921925) (lf 1130512370469748792) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 7674674293757002055728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 9372026949020989390894) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 1130534364192292972) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 9445804931310846591046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462613) (lf 98967589650476) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 891797947766325260) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 9445624755439914237964) (lf 6510321749) (lf 6510321749)) (lf 140753999134952)) (node (node (lf 127005875364007) (lf 131951596797976) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 1071941933532561430) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 7674674279463350894614) (lf 6778560549) (lf 6778560549)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p33099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a240cc30b103142c643a88d30c8d42be3138537084942b6844804f11a201ec401c8b5100542ae31d832f80c610da196c32d06da0cba854c03120d1429e18381f9204e1932852c841101b23c440650a3802200340ad48df801a057240cc61f00ae07e217dc8df10310bde17d836505ed42862d984270a89427e2c8909d8b56172a7c7c06f1f1d426e0a485b70a91426608885990a59425e2dc86af0f593e5e1e58f9695af0e241c98ad6a12b1f243de8ad2a12700c40428163802602f20afc163002a057a7e6c7591f99424601d81e8a11f11cc267508d81ca04827adc4fb0faa174234ac017015a3d6a348c6950bbe1a42845c903109b23a442650898c3a192a843c51f0af5421633286bea107025405c41c186d20d8c2d881c08637034400c431786360c5c1c050818d2e13327a0c6791e8141fe1e18326a0fb03940ae507b8bba177c35f50798fb2174283bcf071e061b0c7824f499e9209a283ac1971fda06fa82ec87511a5212e82e884a8fc31f844655073804e08a40f0507181ca049a837c11d05e941b604a80dca0d716cc2bd5069812a02f2808c2b306c2404447d505d91fe24327b7c1971ede15ea084c10920b941962af9064a0cf16b42e590658ac613322e9c5910b2610720dfc5bb037d17462e9855f0ba124562ca8ff690e724541b0887f10e5418e1879061921e218647a8860a0bf183c20e85990a4e3cd282ec5991e69416e1278257042202ea7ccc3c91f3106be0ca81aea0b316c42e5505789461a2a82ac0950175414e0cd819501754146282872ca09f084400c5025809e4092826c30703f1412e1de83e2a0931fec3f0c7e11116108a823c62b0845411602d8424a08720dc475c8df11d541061b4837b049940fe0208122a07b18e42f4503b83f240e67a687faa06f16b426750358c720184102503380ba3fba818c079106720cc817c8f90ff940b6467885591e22152815c649205307dc813cf4d1195214647b88509137402444d5025884601e444588f70ff5408e49a902183922532646c44d08822d225f2cc8d059a2f9280fc05d099d407648088a391ea228a80dc037083540662f4878d0e4e15ea80bc935202b25b4809c1c712994046485886aa01f0ea41ed500d8b061e52805c831201323dc44550078ace15e42535005860e2a9a801c05f010d40060cf89349b6705d40b7817b1b653ffe02e8063099d24b64968923027624627fec38f0f2d1c8e3c687229ff717c422383fe9ff311cc253423b84760e027fbc5ad0b951c8e391857a9feb0b342f9802b03c53fce02b830503ee3fc619e883d11ee21927f7c20f013203727f6c0e50245030e2de83cd0f6502fe05f800f01853d4e1e28f529fd7165c20284a69fcb0e4c33e879a8aa3065c0df44918b5e3f92246c48d0aa212427f4c57f0b853f9e2c586771e813f963c587d302570f043d94125824a004409543ed806a18441f5c2eb03dd023e1f6836307d50236047800d01193f8e02f808c8fcb010420b47e380161f943f14fe1812e125405e4fdf9e7a22da7bdc29f1ef53f761e587b49fb7181420a4fd98c0e19727ebc6cf0c3219327eac5f303c13f4e02382049fa318fc1024fcf863a081a7e6c3c70f5d3f2e28e85230af50af615e83809f931cfc3c24fc7856a0ca27e2c041024d219e4f788669f8723dc4654fc181ca05823dac78b0f6921a646f88689f7f010c00c4fbd8a0615ea7ddc41d09d2106a24fc60b093e10527dcc60b093e1072476c5970af5236647b88d88fdb1fb44764fb7896212dc29f857a97832f0c5e0857a9f6b27bc4664fb38c26010c20c4fb1916a221a4f7c8f9106520ee19a89ee8fe3039c1c0426f8fe220ea04ec19b013909ae137826b07013ebe2c9847309d6129a7d6c4bb09720a1a7d5c63d040d3ea6072815a9f4f13d42e54f378b2a3cda7d2c0db050d3e8e1d081ac9f43046c08480189f3f041408a80189f3b317425d8c58835b16640d64f9b8b2e14aa7ccc5bb032e036c0e04f8b832a3e2a7cbc78b0b721af43d94f958c7e08227c9c885101323c44044f89832a3e2240ac8df1029235e47888d69f2323e44414f8f8c7e081a7c6c3ff11ae23c444248a79216229a456c8ff109522ae45e88ac8fe71fcc4554f8b8b363e261cd81ae9f0f221c45a88389ee70e647b94f398b363ce23d7c78b0f5d3e163258f83910623e446648e38cca1a32375c8e30dd53e0642d88f512013dfe107828292131fdc48248e39212242c47148e7823e104c29947f58fea239a7b3c3911ecd3df679e88fa9ef70e641f14f79869e3cea7bbc37505153dd605981ae9ee7083c1294881907a23dc4404f59874e3d6240fc8ff103d3dc67b083da9edf03b40df485991fe21627b6c5010a2d3dae280853c9ed319e41184f678b1e19e43cd4f65856a3d8e107839d07013d8647e88789ebf0e7c0878f349ebb249c0e889409eb706bc0d5839f024d3d66159830e9eaf163c3cc4f55822e06327a9c197028e06fa7a8c60f08353d3e4188f4d91ee20f243ec91507b61fe63fc887c917f1f8445f85da9e933d243d34f4b8296062a7a4c911109f23a44274f4781ca00627a2c19703813d0e281852c9e831bac3cd88e511fb23fc47e48279216209a79fc913105b22f44164f3d9216242279dc39707c53ce60ca80b71e6f0e840d747f78fee208a0d6c195022206b279ac1950359) (ReplayFast.packedGroup 6 0x409c8ba4e2f9c6638dc2238e2ea237014c88d51778c3e07da8bac5f10c9145ce31b84369137187437284231136139a8b8c4851ff51c863c487210f0d38ce220843b1c65363e6c78d931c4e45a471150cf9c46433c726515da2ba411a8b7c5ef0c9d45b63058418a1f3187437290f8a28b1b9436f8e50a1cf03948624e3d8ad215c42674e2188f600626c8d10122c236446c78e271b26388c8a28e469b2318147128e211b2238e41e9825b00a61b7c87386170c4a18a432e8e3b1c7e1bd43b68e410f2238f28b5c7d9011d45a6823862b04b645727b3c90d11fa3d9a8b3c5b11e893e1624280290be23e147fd51658f9a17428b1c5950355429606590a503ed458671a84411c89457e02f8088a2bb224c42381f6a28b18ac1e9825b0dbe439a89bcff70b5a4532898c4d1222309cc881c6390409440671a843b1c6143e621190091196193240ac5bb079a3d12005c81500153da66c98e451c4639340298f69209943160ae8161078a42b62dd8f449ed3187c029884511223da471a844108453da67a688cb1082237430f84370c6e3da472450a78c7e10da7bac631086d3da6366826522893d6630f90a69217111485648ff8c3e44da47cc5ed222123de30f902891eb187c89848f1809a440a474c3931ed1239e01880849193017404248c78092446a37cc62d0df1231636491009187013486848bd80b6431245dc05b21f122d62cb88e69167166c7ba41a3831e068a43fc3351eb106de0c881b6904b21fc41248a5917a22ea44cc8bd114921d645e88988fdf21d43f7481190ea20423f5c8b50fd5224645a8890901f22d4407489791d2225a42dc8f510b5204e47f88128fd323fc3f440e391fe038a44ac8ff112921b6485886c90bf242c42f489d91e22272417c8f1105d201e47c88068fbf23dc3ef45db9192176a458c8c70bb522be46285da90df230c2ed455d91661572436c8af0ab9204e458855c86c321bc1b047e990da0d82071c81301c5002e3f4800a8fcf1f9c00547df8fbe002a3f5c7eb00151fbe3f7800aa2b7179c34650eb832a43aa86ec05521b945662ca9058a1a7016c86950518f1a4142839c5f920e5425e3c59096a08f016c8234f7b877a3dea095c78b02553f663198fd89e6f065479b40f1833203c2396c78d0e591eb63c587ac8f631e2c3d847b38f161eca0d4c195035106ae0ca81aa836306540d8466d8f1e19b20dec1970379070e0cb81c28377065c0dd4f57872a3d5a7d5c06b1f551af62dc86bca21b18ec8864fcf80d63f3a061c78b01853e560378f949b1f015402d8d8ea2af126c20c51558a0615128a9c13f0031454602f914f8302022a7f1c1811fc544be30f912f03f1095e23d857a84a309441b38256a29b158c269514b8d661c628a4c6c30c89451e0318088a28b1a7c2eb8646a27b1b3c3234fc38126032a7b2c03708c521c62af8563099d20f630e883d1f864222173c60b05cd208e1e18f6484fb208c1b088bd10e109e603090350c7209e413e913ca287018486b484790ea211a8a0c05f0109222e2b08544907b20f444581f9084a0bf429a8160a27f06d404980c8a27b081c189c313070144ee06e82a720da0ab404c870904a940a67eb825d2051029e0cf80a6a27311cc255513784ba1b3c8155135806e44ce0308088a2634134897d0270c953eae1928faaa25b0c7c895c63d040544a62dd88a188e61332135c207040a0c4c13546958b361a52402c8ff11411c8e43a880500f903b6391857b01da143a843c0e90af514962929086a24f09940fb50df8c3e437a892c61d2091448e30e8422a243034c00c511f864a3e3a88ec31d1f1d446e30f90d0a233025c2bd51178be218643678648a1af18f486b51158cce15ea889c6650d154176402905d0c913f7682e88048d7b1af47ee51118db21922887c4c70af544360368543086d442e2cb852ca21320f447b87fb00e9441e3af8f8e8df31be432e48d591f2235226ac4730af51346268856b09a944162fd85130e69440e1838ff12099202e47b880a91bb23c446e5101844e17dc24490e2a1ff214414c50fd908e21d447040cd836a0332435c90b10d60d8287dc3c10fa20fa240dc87510351a3e30086650dde1a3a87cc30521a543de87981868a6705f4045452f8a5e158429950cfa09a433c42350f58066022a879c033011143c63af854aa1df032c876c80d111d43ae2cc81aaa1d315c42b58544a1cf07dc14d885190a220f240bc8f7102d437e18281f885cf00f486f42dd85ce0b741c050e588e6134a871c6610cfd06fe0df906ca18b0c2c85790d3218a2242870c601007a114486fc4a308310916122888aa1bb188c21150db829e062a86cc5d520492306228865c910f23e446085da8fdb1fb444348ef91ee23ba826c629209901fe332868e80fb01f4000807ea1af0c7c1034fc182fe3f0219fc3d3067d43563159024a05f085c1c04883a05e220a869c62b03f13f3e3198fcea07705cc182903b00f9434612d81f6a19f21d44499046a19b00e47f650cb85860cf2864c3cd0b7a1542858d0b1108d091647b87fb00f508e612282390701431e7c8888ca18b22d442250bd912242f432250c38bce1afa860c247094602f285fc5ed0c9542ee85d864aa17b22d446850bba012232a85cc25d03ed1536229901a8a97152c2b4854ca16f140c2a450b5806e0222859c7210c1e)) (q (ReplayFast.packedGroup 6 0x440a6b3cd911bdd2c8600c815101b9205e8bc9170801300246c9481186920f8a334c47d0d150a6e42683608497015486e825f21dd033615a82f0814f18f41024009814e0a6c8a1800900aa01843348439049618cc7e78e4d040a37bc12c80cd21da42ba2e0c56f0af2133a271c25f0d3d0a6e0048e43083e029c03086690872092c3198e2d040a170414d8e2707a613442718e4f0ba2023c37386b31641138e02a86f50ee239343138423111e227427384e30dbe11f4723880d8c02444a14dc41f05351706053824b0cd2002472184390b82393c0308633040e081412c80551022223c40680cd019637bc04880931ad200c404281410031204602a84230c4e4402125c009014e092c334429b80c244c2125c0551c8610e420f80612262092a13cc5270839092e71390f91c89037e2f1868a801319a406f8f931c4a20446098c111c861b942f880a700c210e414d91431c7e186c32288cd11963e44405881722e2359c01884d10c7240d413c820704b20bf418e8ded00a206d40638091000600247fd813d08fa120c0b48e391b72092c0d280c085371b9403084391c5619341e988cf10aa0a6c12c825f220638ea408ce43014e19a431f86e50be2018421c90ad1c5a44748a18def040a393412c861b019a204432250ad8dca10e41e9864d119e215444e829b053a1394273825f043611f424185c11c92391c72786f10d21033602880cc9c4b19a47128f939c6a11647224e258cd2037c05380611f2644c47124f938cd2029c03084391c8618fc713820522223e6489b8e491f26393c7cb85c113ca257c3d081b51c9a447c6f74f9380c2444472482590d9a18642f88645119a232c4678f9111b222748b8869f09ca35a4330847d1c8e091c38486909f0b3e0c32240a7814e364a71bc3bf07d1363e2fb80930052089c0548f9307fd224e2b4852a911b0efc85640a7911a029c33484391b1d223671186691c6e029c33484391c86389c3278e44905f166c8b047ef89063fea0ecd18d09c9037e71a84531c61029e6c98e230fde3e1433484391c86411c447889d101a22344038f9100a6433c06f80a70026003402f8def227e06d48d080c909c6000c2e091b31c9d029e47380851ad200cc0538dba81bf10e4823888f113a20bc406888d100e3e4444980530106037c6f7913f036a03240488003234246cc27185c11c9d037e0b380df02fa38b46dd802d014e35a48d98e4f0b820f5c27181d908fa120c0ce91ab1c8d46ce38791b3090646847238091048e032c12c82a8a3670ffc2fd87771c95029e0168093090a029a867c45f1c6143062c985c89f0b19a43f78e3788b238d23f7cd931f0a19a47218463087200dc7118e451c6a38dc0299047111e224c804880d1196467472390cf01be37bc89f81b52182024406440df80be06044738d69012603240d9815d20fa037c3f78dbaa19f388c82390091196014c7228e2d0c9a192c86786e10bde393c3b58e4a8fdf00943f751b18c161a2a8cfc84503f546762f686d70c893e167118f851b25437e02b90de9f0b19a422980630872390c8ce919f11ce39147188f851ad1467e0c08def036a46c28cec0530cd2114c03184391c863914716919d1c62187c17e83050be237bc32588cd11963e4440591711ad200c4042817d1b7600b47fd91a1002e02448cf8164a36345fc4a651af8b2214aa719d11b0dca38ca327d11b0dca3d3432751ad88461b3485e51ab848e02fa8ced19d1c6146a646591a7a012411a85dc61d084617c485d51a58be2192a8d1c5930949468623e8483017a091c723519f836603227c2c61f1f0946762f8912ea33717bc3255171805245c28ccc6e50c9938be2fd840091a71394324847d1c5d204640888d28fcf1f9c0655197806e465630284189c6f187c3158e36a14b096c85246698cd202328c2cf4d03e545861cd8f34a26b0efc0dd46698cd2364a880c7711c9938be2f584189b2314dc72646698cd246124e7c3c50375025e04b80ba936b26d409d89ce91c30adc078481b80620222334ce432202364c40d88e1030619a472191610c0a38b417384d10df244d46c848e1903619a40188e2f1c86061c8b08605083610642cb8e3d0ef614b240dc66905ce00c47178e4300c642ac7ba90a722e610dc30b881b0306461c3c2481b82ce36ec6f78e2301c206d472280511c8e393472486d70cc20c2c132869f027a206c47051938b3606aa3f3c80d0fcd19a63348d92a32315ac2e546699c8619a48809184a31f09cc81a518d913a2212880d10100c63dd471884471c8919a63348d92a317106420b860f0a59193e465864d8c9e175432651898b6206f2334c669230b38bc8c2513f9ad244fc6f75185a30a45fc4ac51878a4e3d428c2c1b51bdd460e0318f748cd342d40308063006e460c302841b0832165c721918509a218b432e86ef095615c433485e90e6e14b40c18d911c59461685a80632306181437c84d0a307390c85a806322c111de23b809ca3033044609857aa2ff16ec0de517d890a0ffa8bdc6011ed31bbc32e4e2f9ed2017c7178f7522be00cc018917a9ed3017c7178f7522be00dc8808e429c5f3da4721915f002200dc0188e2f006645ee43881ab128235a40cf8dba9ed3457c008805f218a017c853910d1ed2390a717c05f1c5e443485390c51ed3017c0c08f691c5945e67c191749c67) (ReplayFast.packedGroup 6 0x4c161c3828f26094c4e304868d2623179c3a041f18c2207c2987c5b30866135a986c3cb05131d5c2da87b0850b0a241b78284a61716cc0a18548a613044487552e3873e4b8a983c7cb0eae425a35ec7570d793f962c0927b1fc94c161068230a60704b406281b6a603044429552ff829a062a97ec5951ebd4bee1e087d325dd4be628580f0a5ef1f6492d52f5877a0e6c979c35525e521761aa885ca5e71f641f347a98b520ee43a487a8a5e3165444c52ef872e0d3c1f352ed80ce0802975d10d214e0ca283fd07f12014ba634d92e7877216a43d352e588f60272971c10f03514b8633b86eb89be1baa966c60d03d920961c885870e66209448392cca187179486152df8b161e6a915c20d24551c9e393850ea5bb0a449434f3f872e0f9a3d4c13b0f523cfc0db484990d6212411652db86a20f9a96cc06b04014b5e04783e7077a0aa20f5c60d03d54b563eb927485970b2c0d14f819f020b5295cc7db25712426966890903454b4e2c8925aa5a31f3c7cb4555891e15542e148998fa616bc2e6485d87360f9a42bc3bd05460fa22adc2d710ae217443588990ab6145a967c20d052208c2966c67d0b161e72965c5af0f9a1732964c58b1fc94b1e2ca929ca58b11cc25252c385664b0639992a0a57f1f2c3588fcca0ff228c28b48b183fa41fa3f5c7eb11611a0e34386830bd14af61d687a4a5771f5495cc4f30ba120461dd8810a2d70d548b552b780ba022a95ac38f0e661e62959d2570a794ac634d8fe6a55f061c018915ea1f70a9487d52ad8d361e9a23fc86d114611fc28a52ab8c16106a954cf710f314a9e1ed8f610f35418683087a4a54b045c29652a38b2a3cdc79a80390156040400c52a1871e49cc3cc529f8c1e106294ec5ad09e6172a94dc50701e14a661aa83e2a52f165493f529587821f3c1cc835507cd4a4e08782f4a4c70e6414f9262a523140c2a3528f854a4a363eb928b86aa023a944c11705e94a1e34d86eaa50b10cc0a6854aa507143c0d3524b8bc2492a940c5950fb249fe2d685cca4fb1f5c1f4527b920a22942e1527980da3ea2375c6eb0f4d49de2d88f5290e71d241598872a4eb0eec1a583e6a4e73e0416b527185f249be1ba824ea4db140c294526b86de093a934cf7d1ead499e08e8f34a4cb3df43cc487390e61ea2931c3bd07d149863a487a4a4bf1f6492c525d856621aa92dc5ab0b99161e1c58587014603f40d152598b22173292bc8ab1225495643a8904a4a7182c928c24d04261a2a927c04122d949360cf8dcca497179c3454f3b87760d0c79d5249807e07a27c4c5951f1137c62ca81ae9a470eec1a483e69a2f0f0c189828a9a2737c468b805b00b2344a68bcdf11a46015c68b4df1809601340278df0a48f17fc8e652458c0e490e01a81eca30711648c15241a3de0b3c433523f809201d291ec179239620cc03e41a7807204a40ca81a70af53d1e0328f46a47718ac0fb5239a062473291bc0e70581364e0338d92a46b00848189216a46716dc2a84361875e09a44278360a463187c2f986e50c9138be2898e2e9fe322ec1828ff09b23019c6c8522f8c3e192a916c1350fc548ae4358849046148a637b865ca44f00ec0f6522590d623ec3cb52238c2207aa1eec3dd07014886316865c9183181446052058c26481290fc5fd05a601d441981e2a3ef00fc8fb521d8b6e3d12392c72505810cfe0b3833ea26f184c0219136a43700fc30882ef03dd486601e8416a42f17cc8e652158c26010c20e5213a37201e2908c22312c946e640191b8a41f215414c520d8c3a1114010866b8be6417210cc66b0431482e2f986190d9e46f48e652098c32192a903c01d009201e2902c0430835477e8ef88d0a0bb417403c52039f060ffa900c26522ed47fe11e8380a3fb113c8ab51ad8c3246b28fdc60508b6455a8c3c041230d455e01e9156a3f3008c812455d891e225c2ae510f8986443a85cc625217147de30391f585d207ba8f7c2cf23dd47ce23e91f18bfe0ffa8edc625003a476a8f7c5fd03c545f62ff917ca3db188c8f451eb8e22116c32e51e9803a409223ac4750cd9479e318865ca3cb0ad419551e3803a01d2433c8670679457621c915ca3c321148efc80300f109ae037826aa3bb189402691db84ca476603c903903ed475e3119024a3ab114420c51d3846e0e028e8c89d09c9473e2428ab8a18f11f421190c707fd3e167c283fea39b009c11181e0a39700b416681e2a39310f402c90baa38f18440f751c59f6a19328ddc02f087a46ec0f14e399c7223328e1c299205b40b432651c18abe15228dfc14301e144fe01a8061227d46f64f788cd0c9146de8db841aa37727bc4669088a3732344326506b8a0641aa8dbc597227146d62b485caa367222413781e2a357067c49b51a1a35219228c6c2cd1fea219c1a051799efa1e9a8aec5ff03c23e1c200513f8c66181c89bc207040a07bc41181eca263184c0f7511f851e2472880c36f04a543e643987a2a1df06d44ad50ed88c21c4432e50cf806e117404450ad8c2607b281ac24103d93e4e2d990e49c7f017c0be80849c7716cc2a24e3993de078a719c06308b20222715c03708be0222712c10f073e166c79a44af8c3e38ca254c4a90ac612ba6f6c62b00b609748ae4db98d121c62469c61d0882108c4479009113a232c4694d9384fe18e41044d9184fe))) (q (q (ReplayFast.packedGroup 6 0x1fec3ff88d910aa22749088c39188e300436982232472139c14e8ae50bae1754380869d0f863142908c01d00f21fec7a6819b03323efc85c8c1f04462a022f1c6310dde230219fc07f0e4631841bd819906d2066c5c58b531992310419f8c9b1f7e09349088c18867f0cfc67a804d003a121422480790ffa1fec7c88f4d07fe17544619220867f013400e819903361b4c12e90b91082211442a8803053201e4111844918323efc64d407f8e4633645a7833f00fe15e42b785e30c62135a2f1c33f00fe4d2c38186010bc64c9a673cb6f188e30d49ba8ba48bc7115432e433f86d20dec2f1824d26961c0c03f8371067e10e47ec828326792cde30080df0cb90cfe25d819b03320da41bd85e3049a3efc9a9807f18c20dc499e82830c66081c17e9363067e013c657433f8aea159c2948c9700f2200443487fd1f22339c59b91f726de0cfc64053638c66081c0cc856f06e20ddc2ba81970ef61db490d832b0a8a06340ae5353803a008c5bd53278af215bc26b4bb7976e4c9c4c1829113914c9e147829313192ede4be899f052a265259bce2f17b5178e9a586010e061a4434685e326c501fe9a586650de62cdc03f86010d192d66657843f192d2c96010801d16d501fe9a58b3726e21c8c6308b8b16a6326c00e807f1832491c2ff883910062c9491c9207009e4c9a592c43f16b101fe379860d164a18345db807ea64f32cc910c4c91775473e01f9326976f13a44b74b37a6961c8c1bd8369049a2cdc379860d164a066c0cc8fbf097211a44b74b59897232ca5a3c4bf05012cde316934b0cca1bcc1b4837b049a18349b1868a964b066c0cc8fbf087212e4429922116a5214e21c8853087e488465948538872488464d4723a6960dec0cc836903361c8c4298b25166e3efc1269370966f12e459b844b088a4dca59bcb47087a2d0a592d34b10a619943918c6106f606641b4819b176e182c7df824d164a2ccc59c8b4b0446009c90b8441106a2d1c40484c9166e4d5c23e8692964b2c9439148538e4606640cd885316b23efc5dbcbb7089611346494bb79696111c5a14b5990a61c8c630819b032e2c945998b5916721b3c1119217106a21549a18299166e096406e4b25889a3312429c72318c22c948e78445170e440c67084bb0d9e30545db8223242e214c9a151038af215bc2b385752302440c65c51cf964a31845998b591672440e36786190be64cdc90b4b258e4631841bd819906e2066c7df910316b22d0c21e8b4709762cdc1438b24a207066c0cc8fbf18c20dec1b8844b088a328464784bb050e2eac592c25f12cd1c8e6308b4f164a2e1c00e91030e464cec8e74723a2062d3c6308723164a2e1c0cd81991f7e12ec9a9880311a2338488b8c96a6a7481c5db51cf803a066c0cc8fbf032e32e464791170be223344688f911006100403e80790a22059c026804b26de30d45f98bd502b605e49a95103969e31843918b87239e12fc25c8baf0126012490387fb1e9a202c46380cb186a096488151cf969e4dfc5c34b258e4631845a78b250d9e473c5b58b91004212e499d8b7ea6fb2dec9b8c60b26e12c966308b4f170e2c949068c148e471c8c5c351df88ce25ba391c5790ace066c0cc91cf1f7e129c63087230c8633143728c9708da121459351cf98c22d3c9bf8b25a39e4e0460a472398c22d3c360937d170e00743918b252676473e2bc856f0ace15d48c09235241601340248cb9186a36445d74b25803a190c2bc81990ace066c7df84a708ce2c9499d8c8e964b00748e78cab0c3a013c8ef4723969e31849be8b870c8615e40cc81950ace15d40cd8cc5270230547df8019192e129c236803f22e212142958bdb111228fc59280f90e454e0691a920b009233842648bb6a3bf477c8ba537f803a4cea906c04f24194df69a586f30d8231845a7819903362e1c6708619241630547df8019192e00fc8ba8bdb11a2200c9bdc17500f94de62bc856f09994dde02d88fea6eb024c12553738972323a9b8c49900fd4dbe0cc8195007e048a9b6c66520794dae3059364a6d317c42f98c55008630129b3c61b0c954d9624c8418a6c713a432e53618dde444a9afc6330cb94d761838a92a6b7126434853598d86191a9a5cc612696337203ac04b02d601d29abc09301514d562438986a6974d2c5c3505d809e1b642f684450c3a41729a9c31d18f94d4622684c919654d3e657844319892b6e33b8adaa69b220c03c534b844e0da41bd825312c9363e2448d8e90a727bc4295349863a428a9a3c4bb199d30260cc819702ce05e40b58c0917d20c740ad5345809a42e29a1c25f05314d0612e8625009a0a6442881f6a67f4cfc12f825b188d4cfe2bc856f0ace15d45d2825d17814cf60cd819701b94cee30e9024a37b46f47ea53399faa4cde4f788cd0c8d4cd602d843d11fd4cce0cc819b00314cc634086850bd14cbe30586090a51026e2cc809b012a15ec1b581aea65b13dc204846ca65707540eb8916a653054c0ab8018a64f0bbc0f85325878a16dc0ac8550963f167c2d08b1ea6470f140a381baa64316dc0a481bca63f16dc0a48550a63b0f140aa81ba885b194c216846286b702cc0d842358ae215ac2a4422f846a0d6c11750e589da4392538c5a10b4629c298dc93f0392255a98cc473095901fe379807ea62f1624399879d203a3db298ac10f05ed) (ReplayFast.packedGroup 6 0x192436086e10d7e1eac63b51db80ee4e2c63291db18ba11349c851db96e601dc0348ba700de30ac0238cdd2726476c25c8c6aa72710e42258c55271f12647d9538b80ee01a4037938b0e464e3c9c8c42b12dd4e3e99f844d09724e3661c825b17654e2e1b8807700d20dec037828112cd4e2634584e9099d339e6738c2aa70f0dec1b88067050e080a9bcc03b26f14e16021934aa20b091c24e80be8fdb1fb4882538382de2da29c0c14f030d4dfe382863316c94de6306824903d94dbe2318088a6cb127482953638e0a18048f353518af215bc7ff534b84864b3299ec1b5149504d609a87faa47f0c14920503984b605cc182923f207207ca910c6f909ad48464bf80a31351483e7a781e0a3db0dec1b48195033602ec05f803b049d473e21f8422a35706640cd806f003145f62ff802f206340c40f0517b82e601f21f5c3eb03de4426174852c826b202c7a681f3018e04d43ef50ff84b6266286cc44326a132f62f6864899372acc64d8a2896a706540cb8cbd032a065c5a950a598ba333c85c8c38a103163c1ca879a9fa331942228c589f9f112c64b4f6980de3f4243dc84d10f5226e220889a997b32f449981cf128d32f60ea8c9b838e257a2e7c195032e253449a85cf039225da2e7c6f10ade159c2e74c898af215bc2694c51888647b25efc25d21fe42e25e3c6010c5a3da25bdc94d01ff071c49a400b801603fa5b2c6010cb92d4e98d89c69697325c66c843d195d2d0e02990a49673182c01b845d26c901de03b8195266600d40198b3916d640045e34b3980ee4ccc1b4837b006a09344b2803318c22ce41118b6496730da41bd8077266600d41268c61032a2e1c11191aa9667485c907883496132e2c1118c1883bb07745bd4ae581f64c5a517c033030d214e2bc856f0ace15d45bf822323011c8e5dd825b1881175e4e689410146261219fc93512e2028c4b241dd8446303207ac37b06e2066c0cb80dd09920a0a050c035266501fe20f937880ef01fc0508b4b067e32ac2eb85790ade1334267807721aa364461c407780fe0cfc0508cab16963184391807726960dec0cc8369033610fc0ee8c931f7e0932050d34b18c21c8c03f833f00ee18042bc837b03320da42b7819b014211f407a85d7099a133c377868f049a3efc4298d91145e12146478ae3a1aa30c2517cb7f21aa2dba2ebc19903362c947df935281eb028423e8c610e4601fc19f8077269615e41bd819906d215bc0cd8b33090a2d0c7df824d01e902869a58c610e4601fc19f80770c0215e40cc8567033602842eb8b391f7e129c9b093788baf0cfc03f85790ade13341b4837b03b60934630934b0e4601fc19f807703bb18045ef40a1a6963184391807f067e01dc300837b03320da40cd80a1088611246478fbf049a07745ef8cb883bb15e42b790808143318403f8723067e01dc0508b7f009e06640cd81dd16d63efc9a98b7b081301e43fe8f9121b20ffa0eec04f26961804630837b06d2076c010824d00f21ffc44e85fb17be2e42050cc610e4601fc19f8077269615e41bd83690ace007458481db0bae093405084a7191e1a3c8f68ca081430284584836906f6076c1268a830332066c00c836906f6076c1268c61003a0cfc0ca80410812104c5178ae315ca2f5407c80fd00fa20cc0ee4ae5803a013c5724b0998c201fc391833f00ee4d2c2bc837b06d215bc2b38575161209348c0860123da3142584c07f067e15e40cc856703363efc253819b03323efc2328ab88bf71b4c27240a196121ff463082230436007403f934b0e460cfc03b860116a602848f685fb18a3307c5efc6650dde1a322fdc21b0af206642b7856703363efc25380f58d1e1332050cf910446086c2bc8199032a159c0cd8c111f7e129c64783ff0bf632f48e78bd5144a028407a4b5380fe0cfc2bc81990ace066c0278c111f7e129c4b84b0998c2088c03f8723067e01dc573804f009a012c61a8c1117e64ccc7e7803f18fa2f540bc807c95cf007403c4a3f983e32248fb8be280ef15e40cc81950ace066c5c58b53199232cc00e8443009e2b9c03b822318323efc2538467193628fc0508019007e2f7c07a83fd8ffa01e207acf910fc603d41fe407797162d4c6648cb315ce013c221801d0af206640ca85670336314460c8fbf094e119c64d8a3f15c2006401f81e517be2c2407b80fd00ee220c1fe4c51809e110c00e8ae495cf013c221801d0332066c2428c9b1f7e3064572d0d924710cfe391833f19b1175e22485d7248d0cfe19f807f26962b9430086650dde18fc2bc85671182129c3454ae595ca2b9c03f8b4f189b325c2248cc495cf25bc32d8b8700fe3314630807f0af2159c57284a715ce3284369897895cf31842428ce10da62b1a572cc6106d20dec0cd81991f7e09345c3819b03323efc4b2822318290cfe19f8b4e8bc718041bb85750cca17a43bd87750e59139e03c903921710cfe5c384e7067e18c421c807f0af20dec2b783710336065c2f1828301ba134a34ec04d221242e22f1d17b2695139e630807f067e4d2c30085790ace139c2539361003a30f402680790ff63d3485c8ce08baf3e1c8be44e798c201fc19f934b06f606641b4856f06e2066c7df8451049a178c273804d009630e46238c0117d61b4c111910d15ca1ed4626870115ce1e8462844e7833606647df801d00f2)) (q (ReplayFast.packedGroup 6 0x19ae20f80c50cd2445c7ce46698af215bc2b38575268e2f02273c00d119a23447c889ef1006100403e8bdb09ce3022327c197181a2f442f98ca10c32192446688d113de200c7fa807d00ea31e40b3934917dd139e07d81e287fb0ff4054803d09b201cc211c46d12dd0ff61fe8003015233740cc819b2356108c23e84a30c9e139c03c87fd0ff63e447a6866b1ff630c4463801900d21d82327c0a907fa108c00191ab0c9e139c03c464f99ba128c23e87fd10063e44468866b1ff648c461844e78332066c02380188847414c05443fd800602a466e81950336000400d8023004219a48d586e50192128c060821b049230045ef87df0c9e13243b040c9a6f23032001c0a900e6337400180c907fa006c01180210846136427381950336030412487ab1819108e4298cdc87fb33740ca819b07fa1b8405d9365017222f410d82491112108c72148bd88fa109412546e18dc213640398cdd0f5711ac17346e189b201cc8ef43fd99ba003401e803b0f561b8423e83fd1f221094647824b181a223e372920c8f5700ec00685790ade159c2ba821b07fa27bc7ea933b23010ff61fe819b032e013c0268049186a2ebc13f80dc8dc3065405f40c981923162335c47d093a128c62e8ffb18a919a60ca819b0cd103260278cdd032a066c3348cdd032a066c06480bb26ca02e423e84a318ba086c1248c551ff63014444842384de3f52064c61d032a00ec60280c9007a31549b4861d218d032605f821b1faa402c2114003815206640ca819701921b84001933b19721864367866b222e17c446688d11f22200c200807900fa1444023804b02ce2fcc0ad831d18fa05e48668bd48cd733740cc819b191e00f400c87ab008e19aa429d053049712742518c92800733740cc819b0036000c01180210fbe1eac125876100ce00623d5c579032a15bc2b38575033646043d58c8e8fbf06540cd8ca10f56307a3b0c19503362eac3d58ba08dc302a466e819503361b84334c01b0fbd03260548cdd032a066c064861f0cd231643b090250fbf008c0108c55180a1eae251876384920302334c0c90c3e02a40ee8cb90cd21d8600d90248cd333749b281dd197201cc66e81950336333c372920d183e092406084e792de128c23341dd8c3e013481440c9815233746158c35188e1b3c9069379180102a603b80a900ce30f403b80a900ce032466e81dd0cd2139c03280470c3e1d8c00e8b7316fe2da43b08b9126ee40ec2f78b770ede2e523b1c61f00ee011c03c87fb1e9a45dc3b1825d204a31623b1c61f204a32e2273c077008e31945c58c4119ea007427346699fa219a46358cb28cd311143b140c9815212fc03b80a900ce07743d580c919662e2c6208137803a4352064c1dd015204dc3d58cdd0cca01dc02380c90c3a40942119353003a223c3058b7317062274372866909c903260ee8077008e316465586e501911eae86c8cc9088a32aa3b0cb8b16d22dbc5cb8445117904de66e86f30d8201dc0ee804700e6032409b801d17161114235896e826f01dc02381dd0152019c3608cdd0de603243b08c6b21aa3102064ccb316fe32ac00e844d242502a60ee8077008e337409b80c9196631645d78b7f012600743b192070ffa1fec403880b0196097c65c8cdd0c1a01dc332800d03da170410d86f30cd202a23b1c44d195610e4225938f191d032603b80470192111430e876300d647a430e844516c641243d54763888a01dc0238761003a2dcc5b1916916dd1d8630e84452049173e23e84258be20ffa064c077008e31945c58bbb003a31ac03c87fb1e9a03245fd806b188218ac46140c999ba31945dd8b8b00ee31ac9ba8cf50cca011c00e80790ff6202c8048093026e18340ee80730af215bc09690af00e233ec31c903d084a096406486f3099d032633285790ade1afc34584cf09d21d8c3b089b5019110966358047003a01e43fd880b1f8504de0ee8077008e33741bd8371032e41045928fd100f21ff43fd89ef2012214c2e7825905020a1c03587df18ca30645c58bbb17f648e411180930fc61754524813708491f7e03b8047164a01e43fd880b2012410430e8425174e2e845b58be90126031c09b87de974f01dc02380790ff6402430e842510161ff46088ba716e62fb404987e3026e031a608d20d0c3a337491a86e523f24df45c14853996631644298fd518213f468208fd118d632cc5bf844d089632ac6479371220531ae2228cd88b9f07742e7932696132e8486e8c1e8dc33f4462c8c6518d6186481245cf83ba2c942e78fd118b24cec63245cf83ba170466e86f312ce410458441dd80ee33741bd837100de01a414091db208207743708c8912ce173c584c965052225e20eec07700de476c1b8806906f60a04023800d19ba12e45fb81dd188230046158b6f161230c25fbc44f26d5077603b804703ba31ac67a8c1f17223284584c44b24690776592904100ee011c63b8845100601e45fb826514f642cc0ee844b161142ce632844b18a931de31290b903ee09945d34c739882311c88b8c3098df113c9c74bf79776112c5d5413597662fdc5c18c390f560074049825b02691eae03e920727051b861b8807700d20dec037828100da33746158ba718ca2dcc5f68c5d0c3e007422691dd240e31ac3fe87fb1006199431b8f911e9a23448b8881918aa31cc8598c6f0bde) (q (ReplayFast.packedGroup 6 0x11562cb847320d5102602f80e502fa05821fec0610c7a44da1bdc1c5039a251a13fc2d303c5080e02d91ac819313a4847407f89321a2a001c003169e080c999807f0ade15d403180610102017402f854706e20dec140819712ce246c4a6897502620ff45f6407f98c209fc03b837100c20dec02e828112ce01fc0318cdd0e4603244b743fd97d6096c5ce40c996962ce40648441195d01fe13f807719ba2f1c031807e84ff080c13f8088825f17fc097427f840633749b29350849705940c34203801a00c403b412f805e092a07ace2f05a646ca064d38d18b9031e01785ff03c101fe2bc856f00ba135a001ccdd019201fc063800316b203d49a740c78192000c66e857906f615bc1b891ab025e01dc034828107fa031a097c0c90332066c0978069003104be03f843919ba0b9c09784b9189904d6381868a825f15e42b780c789a601fc21c8cdd000618c4054407f800604d403f845512dd01fe66e8003019204d4101807f18c21eac03b804700f21fec7a680c700ce30d485c84bf1971031e2b7807f0ace15e42ba8cdd0006032409a80f5191e1eac5bf8c61040601dc02380790ffa27bc9239181100221a43fd880b1e9a18045d7849d012632e463b825f186a031c31981ef00d64e1c1618bf305fa0d1c3f18c7d025e0cf209ac5790ade09fc266827f00fe337400181350c021994377840900e60fbc232896e8813415c647427f8192066c0cc8019026a000c66e90e1019246ac630837b06e2011c034828107fa4de413f43fd8c6218041fe427f881209fc64990a500464782204c1950336307c650802122fa01e410d87fd01823e448f9427f832a066c369827f0436030423e8409217247444204409980230c4010934d23e109fe5ef8c0122fa30c209ac4090192318403f8077026a09fc0238cdd000618045bf801d00f21fec7a685c100ce30d485c9361197112762ea8bc688130324630807f00ee04d413f804719ba000c300837b06e218c48d5806d00d24754140935300f21ff42f1840916de2da45b1903916ed10261bb8371064e065c2048c3117d62e94242809312b648b44db44098bf610245f7849d1739178e66e85e3191117ee63c8ba9093b121487f440986e20ddc199830520720c9c5d58485136d04d60238cab235601b4034813484ff11f403b8c6101923374001860106f60dc4204827f0c6246ac0348281132e4cfc1fec6650dde1afc1fe85e884ff01dc023807f18c2000c66e8b7f178e007403c87ff113a09fa204d00700fe000c2288cae84ff17ec65c407f80fe00745c3807f004230549bc8cdc840700840118195033603d49a98c0d093a1d8a03fc0c919ba080c9b2807f0406107c66e80030c0215bc33286ef0d161a3423e849d0946086c1248409211e09fc027917d15c509fe0cd819704fe019c06e4409809e1024606420380ee3374001841f12de080c2ea806721aa30f22eac6010cca1bbc2bc856f2711080e0278079100221a43fd90091e9a1ff403b8c610192337400186010af20dec2b783710ace15d434782870dc218cc03590250baa188c5c88bc117fe48e40498b090fc607bc0708203058628fc17e817306791a3e03b80670d1d1b8620f8ce7267e48ea347d0d50dc10ff62b7837106ee15d43a787b10eee1cb2125c3ff1f0e078207ac45b26d5032663080c907fa3374001824b01ea15e42b784cd06d20dc44b784ef16a60fa43be83e281eb18cc0068077007a10e405480f487fb3374347800284970ff4064800d00ee3374001824b001a01dc01e8c31186a10fc00d86e1a3ae311a347c00d049601da1fec0c9001a01dc66e800307fa092c00d804d00f21fec7a690092172411c65c43fd801a01dc01e843901ea1c0c24e8b3681eb03d421f8449195503d664784431925032600680770006337406480f5007a325c01e8c4d009a00ec00d8cdd00f21ff43fd8f911e9a42e41fe83ff182a338423e917d04361a3a1fec03b19ba17fc60f824b8c021994377868b016a1a32064c00d00ee00ec0648c3d007a092c1fe8c97182a32042ff923c8cd317fc8e544e789ce193e49080f91275139e07e80fb122d0ff62ba8567001a01dc01e80390a5606547c78973126a03e407e891b068a25a2125c00d00ee00e45ed40f58c621c0c22a8b648193000c00684390c6201dc01e8cdd189a02a63818b6480073374054800308720b9c7e78cd8800733640548cdd032a066c00183fd01ea006c01180210496032406087df0492390a07ac3fd000602a427380f50dc2107c8d5803d26e6324a07ac0a90006139c07a91ab007a00e401d8c5519421b3c32740f58152000c1fe84e70cd233740cc819b01ea3efc3ef8e43199e317461c85f30cd503d661880f5009a1d8403c47df8c1647f23b0cc55267e1d82334ccdd0496003482944e787fa000c0548cdd09ce19a4006804700d24d9462e87df187119a627383fd000619a4370c4b91872013437084b909921f7e5d991e1118d19a627385f107de0ff4001866918c11eae9b28cdc8cd303d499f8669009201e43b0c7fb10063d34468917718e519a65d286690cd7013447f44e78152000c8d5803b007217c41fe84e70cd62f2c5ec911709722f8a335c003235602a401c803b0be2139c1fe8cdd032a4dec3fe8f9113de22f433584b91c863f5410d80be8dc312e462e466b86f60dc433582871ed1) (ReplayFast.packedGroup 6 0x165c25253538e7a1ce45f4482b8b764392414c5bb1ea5099e414882b0fd2213c13350d989e243629a8c30110d542ce2b985650a551f463e890b2a69f3e3c26b4145828a45fa9a4c8d7119d4d1e12082f0a67f01740308280a6771aec10382809163052c45842e386ea0b8c127526ba4d60f928ddc39d03ca46ea999c3bf07cd4c9e31c86bea61715ac980c0ab01394b7e39f8fbaa5bb0c6c8bf52b588521342956c5090ea21ce464b52a58d064a8e64785e8a527030c3b98c2aa4cf0ad419352618b76491e2a880651e8948f61ce8119016206a291dc08511ce00cc0d4523991f63cf45845235863606ea17fc55f0ac6135a130c2ff04c148c6213922d8b66133263bc031010d31062d98c7691870e74620824105d2230a90fc90d161147e602e91f90109480602e808923f3003c06e5141a14645028f8c50f0af543e62dc87550dc21eca170c2e1070109861d7830704c243e23efc14723e21f7a710c5bb0636070c26981451c4147ce2dd855121aa3d128f8c32b0c7a081403381baa3d70e740f2811905e1478615a87590651477e02f8160a3bb0f041f351db802205828ebc287050218e48eac061040d474e7528ea10d863a8a8e7c7591001472e2d28bae9f4b083c7d24bd98d0e2f627d2c3c91f4946ee058824ca36704b42a84c1f8b32307a8d6c503136902de05b859b227146ae2db865b09e2109c2358463006e021402f80d7232f38f42a3512ba2563e54100806b0a9546063e590b2a26f0ad482488230f1a44da8bed17d02c1410e8218734a2fb0adc07282f0a2ef0adc179516986ea0be28afc3890f311d9e3b387b48aaf155c3d24fa58d663e928a9c36d056e452618d8f4484c7098c3d15137856a208c1e1878f03fd44860a48186a2071cfc17b50ff8e7e045c17b50e18c6a1da22f1d0350bc60bda5f9c39d17e60bc286cc65b08d5435609f831aa1a3085c6474c7798ee151a866c42708c9431e3978fc2a1770dbc12a50b38d5e401a857c05d00ca0612217c14d085e152a856c3f1091942962dd86b32149429e08b82b72015429606d90e48bf70a8410783cb0d6217ec635863d1efd41be0a482e4a0af0cb47b490f0a0a71e3c1098380a0930e740f3873d05e541060a29152a077076c39782f6a0730174044503583ce1cf417b4fcd8f963f32814c03b0179402e09f929a8637035c18d50078b721eca7fec18d1ff7457c0c3430d8a064262131c35f04c60c327e8c0d922413d8e0cc82b71ec53f3e32c873d0f0932ae06a8caa9f87079408982f69f3b39b470883051d810d6e08c835a9c5f076c1784c818e5e320267dc1e520a933d6836800d20d1339e12a8709049933862de8f52999f041c08c80189993165c61a4cbd873e41ba65cc63900d60812659c20b070132ae0678018994315447b78160992f0ae439647ed8fda2e0a649c2f305ea00fc0f64c8f88f219b2644c2b700311e0639e8780981b165c2028c0d0a51320608b8bfe98fb041c00c4c7989fe14f263bc571099931ae1418c6b050d31ce01e846c98cb3cd463281ae98d7019c1034c65807202f2630c39f18bb06bc79a803920d131663e587ae98ab0ae41c04c4d97e60be2623d0510bd131061ce82db23a530f601e841c9873005c0b04c35880a1292618cf4f03bd30ae2de83cd0f69307e08e81b096a716645a94c1989d23faa60ac84d2609304601d903496ff0e7c5bf4c0d8ae21292604c67725bd301608b852e980301b400c4bff880a14ba5fdc42b09a107fe2f48beb03fe0ca25f9c37504a92fbe398888697db094412a820f05592fae3a9875d0bd12fa635286ab0bd12f8e1cf8f3497b716cc2694bd9873a0a840f3820f049d1ab6213854a8d4f1a9c35685e897ab0edc96e4bd18056487a5e5c4612265080e220820281eb17f407a4bc7809a40e25e0c61f1979026e0ca809a84d718fc1354bbb8bfe46ea40bc447102d12be22384ae976710f485d4695801e1a525d7c3b7255926d62cc89b49757167c7b545678c32159a228d1ab08a12ea62f7936684ff17f413f4ba7809e473a572c38f15c92e96285930a9743140c9804075803e01d25cec39f25252e5e30291ea972b0134900419380a64342071c19301c52c962d48b2496130ecc584480b8b5a202a3aac5b90ea91d8e2c987628af3018c2bc4b91805e47c25c5c05b24752e1e2c492b4918318c44604b83805a38ba5bfc59924cd016602c90ae96ef0efc8b34b739ee23ff2459c19511652dbe1cd81ac85cb16ec4e740e785ca039a13cc60f04f12dae02190ac96d3117c8cb4b6580de429a5b1c3bf263d2d662d885cc96a73cd40d780951f412d2e08d81b0964b0ee43d24b098b4a4982571c7530eba4cc251fc5af078e1ec24e7c3c901b6070a4dac11d128f1cfc29648c787424a8a461c565036122f63ac832a90a72e245c3857a82b305644e7480b8b2613ac2e4402589a6158c2e4400b8126009400548018b7a0f343d847ff8abe15a43f1c73f25491f7e0a383c5064d1ebe35780c28f570e7493782f28eab1ae43aa87ac8ec711cc27584aa8ec31d5c3c147238eae1eb2370c6b50bd11a3e27691388bf70f2c35887ae8bc71ce42f445d5820e413a133c2ff04cd039e07387248b8301348bb457988ae206a13cc04104f1159e2f69148893b460c2d984590c0a15348cb85970a061352228c60508a24754037841b1eea))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c15380b7242a44ec0688ccf22a60be261ec4c708d9179e48d81cd1299131e1cf8119007a06a2261c4c7098613c42df8c3d23e21f5c32d83530e3219bc00185e70316435498d51f18fae4cb215bc2b723e14cb661e932a8bcf109c27880110cb611b4996860b0b3a51d41b5839d0bce15eaa3ac0110cb64cb42ce91f100860104a3a877905f151d6008932d0082010c2ce82f123e30de415c91f0a8e7043c1a9818ca8e30e7c6448ccf05e930f661e839f09e2196c38c846d1f72182c20e84a3035d30f61ad8119073e13c432d871908da30f40d453778cfa08349bb546f8c1a490a8dfc2b7237d416e128824f20b60dd49e0546d9f6651b2a28c2e928a151b629582ef0a5151ae007800d01b951a64e081d51281519e4b6946583aa24d2a31ceed1e0611146a45271873a49c2a30c60b082930f63058c3c8bcf1a4c2f3850ea3db0db41b182f880ef47b403b545f9d8e3ae472d8ebb1d864cd62f89334a8bb018c01a8088a8b700d481c545982fa1542a2bc11302060c6aa24c4db12e14cae995893f03a62492626c39d007a010462640f5a8923a9c7448dbf01ea389a8b4d05b04a2093c01c91689ad735ac2448e8680cf01940339266a6374c6c0ea81cf126551564cc828f130d514ea1b896ca8a33ecc175852ea89f32241c0544d84be096c739544b84ca3a92a24ce991a5e1124744544791fa4b22a22c96d2887073c4a6543d9d4234bc2228e92949750f4525544183620064a1fc56101e150f60e681d712ad292e48c81cf12492926525828f149150ee2b884d6a8730ce44b55437a86e259a29cc59f0a714e0e2a19383265130e60098c38a86f0a3c4b25435873e05848ed8107035104a600a800d02514f1e2d3813b036d1cde39b93c690974b3c4258baea1231ee45d74a4f871e50c20f5cb6b03d642442544a299f3e06324feca29149e07144fe4239847238daa19cbaf28633df4604542f9efa1e6aa16c60926234c4434553bf85664efaa15c14b03fa0cb25d0c599174150a62cc81ae841301ac10440eb81d60e0242fd41f10bd509e018818c95532aa454f833515650c86058810d035103ae19180ea847320041cd9333079a16f42a88321248e205406181950f1603ac1c08099047206a41448fc09bb70b346ed542583021542a11d3c923bd508601a8084a83f005c00a80dca83b132425f8462825716e425c812a81d703ac394c72905810d861068360a8373e5c154541981ca06eaa0bc6090e81155e2cd810d0aad21f643e8b08a82b0e2419a8b871ec33d8480751b38b7646caa09c73f25112076106881ca0c704ec8315411829a01740c5435f86da489a14dc18f06be0a6c0d14b4b8b320e840588b4aa44b0e6493a421f8716087c16782c52449155e05981aa84c73cf42ab826280e310cc038540f87121e6aa06c03d20d149ce939879ca8171d442848544a8131d443ad8682a80f166483541458636051400c50198c764062a02c3f10a294efe106838b0fd138de1cd8e368f3b0e3c3ce4bdb8b664efc5ed42d7866e0b5aa01c0b10361238e471866527c550063af8782a7ff16ec2cd88b308e63dbc8a453fd897e44e29fdc60d0d150c3e19b830ea7f30ebc92e53f7a7220caa9fac03902414fce395850b05810b5615982d4a29b157c8a653f187863dfa286c50d0e594fbe00b801101754fb6399858901f64a8238ec42708d51c5e38e84bf0e2d4fae1c78c08a7d34d2433f53e78ebe1e1a94cc3bf25314f9601880baa7c7177435f53e1815e4ca29efc13320c532ce659886a90ff0aec19548218e9221fa13bc0c304ee20523b3c3c70ecd0b1e31885e885370b34163829b04550d7e1c5835e84f71f3c3d8409984f6026210ec21d10d520761d7869b0b4a21ca1afc81d104221ac426835f058a08aa831c3b30e92418c58453dd849a18349ec53db8c0e07ba9ecc03503dd415e3af814f20ad4f5e3038250a7ab055497553d38e761e22960c58f01fa4b029e8c13f05814f3e3178768a263010c89853cd85460ef41f253cb877a0a7c1f253c98022005404253c78e7617a29e2c4570a8d4f0e01f8feca78300ec01c82f0a3b74ed48ed80bca77f135c21384fca77b0e1c11853bb8cce135a9dcc00d02454ede17a803f05e54ed6009800d01794ece0189132a7630e7c9d653afa73600d417853ad821e489c9715255891a4954964534fa69e0a2a0b1c03102c602223cbc2210f2d4eae303860305ed4ea621391978b66465a7cdc4051f354e9e304868ca74b01ac14253a3842a4b929d0c47920d54e7e8458796a73b16d43da539b85e24e1c0f65399a11608ca9cbc60d0d194e5615a873d0e7207fa817c78f205d4e4e35b86bb0bd14e460aa8151003131563c68c54a6774cec1434fbd8b2e3ef210cc56308f6319204cc09904310d6e2cd839f06b54e36285857aa29316ec8a44c7d96fe0e7c0ca859b1c4a22cc34a8c7d17c54e2e2d287491612140409992b2a44f4e1c91382f0a7131a5c2b8930ea70f0bc430882f4a70711ec26b51538b76454a9bec39f02320bdc01d81a8a6f701b40b0448b912a201424585590a294dde1c9823121161e72105c2f30702076c105822ca6eb162c33b879ca6e71edc3d7485f80ca056a131c3af1e7a217c131886a8fa30f043e853718f9e4bba9b5c65b0f114da6836800d210509a61db869b04d14d961df8f44a6c3) (ReplayFast.packedGroup 6 0x1f5c05b85bb27ee1dcca29920b211e1a94355873f0b7613049b084111e8a0db462349b584321cfc3eb93f70b7602dc872811f0e1a26d47e4914b09ae15c42b1926fa8da49ba4dac11f0b760d4ca2084d70ae226d4995544186a64cac39f811d183e46b429793b523fa30062ee8436823f16ec39f84d309a211ec9e0811f021630048bf53f7843202dc3eb84f10b761cfc32d846b084e10ac64993c109a611b42059467136a14145f453c18ae2158c2964c93822e042c862917e843302dc2dd82190de2439464994610e0e1c04a414c938de216ec38384d308f2439438086930c1611b210cc0b70b76324c10c532d8f0a452e88681bc99274d947cc82a684d748541358739187b1cf42f4426b8b7649ba10ccc3d016e324c37d870d09e213b43eb826b1f320e7c2dd914b1ed2086426b514ba8f2514c8ff4a89a57a1e9455283af1511324e3eb8c9328cd38e623d84ce992709ac1cf8c9322961f5ca298e3926594cd60eb891a9927195c3bb86f519260ae4a3f526f9e8a439e1b6836305e538e63eb865b2296514c71c502985722fa271cc65b229610e4161846d08d62dac7b48e991d4234bc7518e271caa17b430f8e39233905667ca815916c93a1e0268f5884d709ac05b85bb26ca0d4c995426b8b76065c05b839f0fae1de474386fd0e260a9c87284d309a20b941e485630aee11ec135806d0516333c1ba82f9205206c2743c353068e1df43bc87d7073e16ec0cb80b722fe3e6493786fb21ce4a8c847869500da3a1a951d4532415439e2dd8f4506da45fc235846d235610ac5b590e705f149bea29839f21ca1c6410c84f109ae44ec7c791fea417512474c51ff850a3a946978e891d42365c72a916988960994545504b802e004405e44cb8572414207ad45118c102de3eb9467016e412c2659353288a034406b80f4a097132c05b86fd0d4a1aac37883530ee61de49958a4b073a412c1b7824f03ce0ba45f18561192e17a2825d23d032a47fc9388107229133ee1ce824f19f6094a630c39d22d1132e3eb84cb18c135ae98d8e251495318698d94731495132e3eb94670fae132c05b86fd09921bd4a398d6b016e132437d86f508d5132e3eb84cb16fe519a265c4cb0fae0d4c52544cb816e132c37e84c90dea034406b87d706a60d1c3b990d918c24cac743c39f0b3651ea6ebc7ab1f6614ba6dcc56d0aee1332171c397209502de05b82e30fae2dfc7aa932a9b07375c0cf8d82983f0e7c60f4d2d8176079493793c08e5b1134905437b8b7e0dea171c353016e2dfc3eb932a8247112c76940b78fae0b8c05b8e87149502de17187d7024602da07ad23d28e102de05b80d701a20b8c07a87d726560e7491e947119124a8c1ce82410e590b8e3eb8353149603d405b877906a61f5c17148c3816a313425442e381ae0344995839d247a32241718ccf05f10b8e0cb88c30372510205bc0b705b70d4c3eb8123831a043ca3340b78fae292c3eb932b01ea48f416d81230e1a02dc276947909761c1c06b80d128e21dac17180d101b64fdc696945f266a05ec48d412381ae034416d87d701ea048c38c8db926554fde97683c527ed36e61ce923d28e232246dc92a3999e0bc26dcd3790e5b0bbc0d4412381ae034432887710eee1c043d581e528e2048a16dc7d714961df43bc8773068e1f5c07a80b701b6035c1008db90e0e12ec995839d247a0b6c1748107049e0dbc8a442db8c820e745f181a924e2158411e81e705b61cb49514db98e3236e4a309482a8830904a205483a89235247698f032903112c4b751ff873a0b6c1748be3035215948ff547b999e3cd2a1ac4db28f53a6e74d8ed9087e3bca82fc43d1a893a6e222844b1da139fe087818c81eb03d43eb8e7f06a63a1e0c6810f263539fe1a99457031912f6306869281eb1f5c82f87d7149602dc07a84ed08e61f5c2dd80db01ae133473f84bd0fae3dd4956947f073e4caa73fc0f509da036c05b87d70efa12f6a29932c81eb1f5c05b80f5097a1c4c38684bb149635ae06d94531a5b34bc740943d1a2705ec4fa44bd8fae292c05b80f528f21f5c06d80d101ae0a9ca2984bd289234b474d8e7f1d0e05ec22589f4897b1f5c3bb8d6b26fa51c207ac7d7016e0d1c3b9877d01ea1c4c25e84bb1496318606d80d101ae514c976932b227631842b08545286a344ca4040f58fae292c3be87790fae02dc06d80d101ae0a9ca29871928ce51841cf8ccf035241a49bc801b01e951061cf8ccf19125102a40cea11d262ecc744547f8ca2195c3bb870119260dd495151bf8a1646faa3ec63f266135ae3808fdb017e51a4a3d84db1ad63a72a3dc94303aa270aa24d44912dd51e67d984150fca183c17b54778c06181c17954758b423f9299acd251aa2351469e93351a994cb674c8d2f1d4247c6226896ea277131c20b50618c0a106a188c3b320c20c4271cc0211c7141d64c789a1051e272a521c5850b0215fc52140b7816e4362626c0431899417e8f882a686f70dec48c81d312650dee1bd81c9122d130e4b181cd12610b8e1ce82e282470e740688c8920920bd4091850d098502de05b8c3d8fae519a261d07506de4a9205bc4c30e1e01a42788c3d265a11b43eb839f0e1202dc06d80d3054232249d68a4a816f0e7c153913b016e417a996c4f10e1e01a461e87d70e120d4c3bc846d227647c606d8a4aa277)) (q (ReplayFast.packedGroup 6 0x549dc43f5873249aa110c6430ee218bc3b687750bbe196430386570c02181437485eb044211f48b9840307ea207c47244039e561f144bb43f5a2e61ccc2018ecd1c9e11f41e8802f03c620dc41c88691f622e441fa834088071ee43e289f887eb059c181808d22d10c0e21f81731df6443470e42218c861dc4317876d0eea177c32c86070cae180430286e90bd62b442018acb04423cac39991df154108863b8876d0c02181432b86430c5e1dd42ef86590c0e1ba455f917307ea11f43a187bb15aa0f043ac875715562b3c11087331e7e2a82110c5010b3e160c30086070bd63c7c6728e4b1d921e4c334883511ae222428b889f10da0c0c33182210cfd222607982cd27562a82181c8a717560c0c9a846698a0219a40f180c70a2e0acc110889f114e21ac1818baa88072b448b9847d0a2223943dd8ad5103e3c7c725802f0806222413780c704360894a0d8ea6903f1e44723881f1d8923967278f2b1d9a207e01791ef1f0e100a374c6e915062afc4728ad109b6207c55f8ad109b62a143c884fd1e112a1627e8f049507239433b8f231e3e391c76287b90f8a0b3c4fccad3153e0f0479f48e5958e2ae456284e10f8a207e27e8f0c8dd327e488a896f22961ba454c8ac715861ccc78f867915060e6493192f3151a0f0456486bf0f721a6c79946e9a29641e426c911522d60a342c58acd0782124497883e70d2e0e0c1cc91bf15962a6c5138a850cee028c37488e5103e22b447e81a3045e0b4c9ba4acda2962b341f891e115aa2a8c33b87331dcd2b365658acd153619dc3dc8ecf1ca60b3c79851e187e225e433b87b91dd127e64fc8abf157219dc88a8abb23c22af43ab8ac10f723c8a8f0c9f515ca2a5c8efc39721ce0f9a4fcd11512e246fc56589f90cee3b1479187b902e205ec0bb8acd1c2a45a46ef87590eae03948ef51bf87e245ce76f8ee30f223b6a8b4cd4f1aae1e446a9514ba1ce4bba88ac5910a5215a42e644b786ce0d8c32c84b1097612dc9a7828b0ebe2d9287fc3bb06960f8a5b9c385052a19e45b950f18b223d0a868c3550fae4daa83fc00f001a020c514505fa65e1a2c3c79114a0b70acc9ef505189de3fda814c2b5068a4a22805c29507b53e962dd8f5312793c1e7cc931a9cff2e1c399907e9baf0ee40db4dad868e478244dc05511351a560ca869487630ec49e34da587364cca6cac1052015325e2c88b5884ff00ac13f450d81a64e8a15fc2bf0a191ade35b90d099130084721483d80b620f2439c3b310e52c860328b2098c301b49754c4d873e333c64482f8988f0ecc5794b438ebe1512544cd3d088e353253bcf091dbe11246a948c3918636546d6825d1b2d230ea26944b1ca91c361c987988e13053c87840b7822e1cfc05b46a586a643fa343c103237d178e2d085a30b3e29da2eac60f0839132e2d085a312c51286035907c88574b244c142ef8ada15dc26942db8b66151a048c2db012109ae2b4943a843301b421b41598026003405c411f8c7e17a2048c0910fae292a08ec03d083103d67d58544816f0e743d582f503ce40a2048c0910dfa086437886fb0dea16ec05b811d023e1cfc07a8fc90f56452c84788711c7a51b207ac73f0dfa1bc437d85bb0ee603d445a908f09824d842088be922a6414207ac0f528a2417a08fc0b70432024408e86fb0dea16ec08f8159211e51e474d415981221bd408f80b7043204742dd93532659047e05b82190122047437886a50d561bec37a85bb0ef21dcc08f908f1c7a324c64b86870bd1047e3bc80b70432024408e86fd073a1bc437d85bb023e230c7a2917f06de01b412993e122e5047e05b809106a61dcc1a387790432047437886f50b76324c3438be905724ab4286937b0379047637e839d0de21a9437d86f50b76065c86c846d084e10ac2609353189a047c3c287ab03ce2fa480c878d05720bd4292811d0942094c1b79419209d047e37e86f126a61dcc1a9811f023a102c2658be8823f31342038be922fe454c28690c4823b31341ce921518c2093c2ea9270812302dc2dd90e5043209ac04887090e1e1c4c15084d1023e0564177947902390bbe2688159023e1de4649811da8923692048c0b7043209ac2dd90e5073a416c3868091023e1cfc7e487070f56375c0f28117023a3d148bf836f078a4e0c1298c391a59024682d8219016e16ec386826b21ca51e474d85bf016e0864135905b1f4a05642dd87d70e1a4394a3c91690e0e1a1c9058c47096213642c181970f961edc8ff897b0b42170c45b8f3d15121d0c3c287390426185c2f18e7f1e0e16740f282ef03124104076809117722d0c61f520ba55a10c410946878e7a1a1a8b4c5bb21ca520a386c70d0ca2195c3b8877709a615c464b8212a0bf0474938505b86a61f5c2f14c93989a105a343c1e70c29084e2f482132549178e99a896c84d716ec872839d09e24ad432d90d909a611b4213842b0ae211e423d8687242a178c384826b0ef20d1c6268c8905f23f040de45e38e32416c2f146878e7e324c9e045e38d0e485420e80410bc5416e3bc8773192e1a0a783c39d20b53a6e4b789b59d3626d26d2cf071e0636946a48e6922d23b4a623c2b5078a4f5493349b59a7a417c6a64219a7ee08642dd80b70e7e26d437a86fb188e3f248a5908f10e238f4937514b8b76452a623c9b50dfa1acc37d86f10432) (ReplayFast.packedGroup 6 0x1c4437381590d82097e19e8efb097636bc334910d0092097c0118e791d562f1c70e425f9dd23bac7318e910cc2097a19ec2210c5e197437b87110d821dc46a38d5b1a6a357488684bb0cc23474685805104be19a4693425f84be18940fb90fd09c507ce6ab8ee308923c320efc7710c5e1db411086e70016056421c865d083610642cb8d571e5633c477d8451221a39e470e8173060a0cf40ef84d9227207cc36d8e4f004249020f9c30502e60134755871b099236bc12d8bc703e600844218e4f10d2432c9ed433d89461c143778d891d563c9c00e869c83bf077c11084190c5e197437387750eda1dc4276862f0cba3bc466b86e91d3e1c6c8868451099238447ce8e6d067a369c025886504b646120efc221083610642cb862f0cba1b9c3ba876d0ee22e5c3828ef119ae3c4489c910d08a21b6c7ce8c892482390a0acc4390cba02dc20c8d57088613b478640b79aae10fc771400b844218bc21c865d0d821b9c3ba876d0ee2002c05b80e10e061bdc8768eab1e4e0f4c7558f231e56077c7278159044a0b3c1fa881f14f9077e6778cf1248a44fc10d8e7900b6097485c8851052d05667278225059e29fc3d58a9481c33b8c21d8f0c816f1dc47198efa801710e41fe80b70442106c3b88e33226638ac04690391cce368c023805f1c1a1b9c18287711afe08843b681671e02002c0f7849d004e4902005c1670a220b0c08b8dd301c2002a05bc3fd0872088420c841b0c5e19743ba877123f6128c0ac849d248a4f6c36d871b016e02320acc43907fa088420c84a30dce1db43b88159043638cc8998e2b011a399c7808efd00be059c2fa82cf1c1a077c182886682b310e48fd822108361db4719808d2072056471e9098893b30a4613849d1c810ff621c87530442106425191fb083e1b9c3b687711e563c8c2fa83fd1c9e0b3c41b82251d561be481c84d0906f44cc7158e7900be38740ef8f4f11750ff66778cf107fa4f6c36d8e7905863aac715808d207218ac02f81671b5e387412d8ff28ea710e411084190836165c317865d0ee2362441b87530e0a44e23a9c7710c5e088421c865d0832362441b86c11d561d4c73c805b118a1bbc3448f27248a2f7c1118e4e918b10e411091b708311d4e03091d5014e1d4c57186a70e3520de36090ed16722f2c37b8eab1e4639e4793822700b62f7a374c2c303de1ba2373c7750ee23b3236dc24116d5198e0268078896f18ac8224341891200a47c688c484430c0c54682210c0a180432b86070cb217ac3ba876d0ee227441a084b715a220dc43486630db63c8c3738ea28db71b6c36f8eaa8cc72bbc33184b913f23aac3648f2693f31b1436e8ea48cc727e474c44b78c5e0c0c1a091830ebe475432c910d15862a3411086050c02195c30387750eda023415682af1c66059c25b801b006212a451786631d7928be26e89708cc7390c7848e0f247e39a21a0c3410ee21db43008acc86831dc4317876d0eea17ac32c86070cae18043028221151a0c0c4e88a77106220dc7a68869068228bc01786631d8a3c7c04682ad02ce09649208b8b05fa475473846638ee218bc3b687750bd6196430386010c0a088454683030cae274453b88311e9a20dc43483410cc63b343628ec7055a463c12c8b8b1cb5198e3b8862f0eda1dd42f586590c0e18043028221151a0c0c32b89d114ee20c47a6883710d20d04156866304b23cac5c586c51cea463c79246638ee2181c32b860104422a34181862f0eda1dd42f586590c0a274453b88311e9a20dc4348341145e00bc04682ad02ce09649208b8b05fa198a517ca2f231e0ab4711825917150d065778c3119ca0d045694ce59d9a1b747404c319e561b74753434186821e447554341859e00bc36e808d02ce49041a082fd052647545c58e7895df391c7918ec51e3e3a8c16783d50682059c0464a778ee21db43ba85eb0c0e195c300860504422a344e88a7715a32b447238ec51e3e00bc8f74ad195a22b4e71386dd1c9d2b4601780c7044a3a048f78ea694ef1dc43b687750bd6181c32b86010c0a088454689d1055e086c0638e4f1c8e1e4472549d19d723b8c7188edb1dbe1b1436e86db059e3b747448ed309723b4415682af13a2086c61843038c0a18043b68771060645ca4e8c25904e62e2c72f43038ee21dd432c86010c0a2a345618ad10c0e1db4569830314ee274422486db1aad2b4e7238d4f1e3e008421f8ef5221a38540b9924105fa0c147c78e7086071dc4300876d22d21dc43ba86590c0218145468ac315a2181c3b6843f06062b365668efa8607008c21f910d097228bc56986c506063cac92082fd15092b4e70b8f2502e6490417e83051f1e39ca568cec51d723b3469c86c50db610fc7638ebd09723aea566cef50f223bda565c2d31b8d2b1621f8d38896f083c30086070af212e425b82548d331a6445f4ac38cb225ba54fc90d11fa4202331d1d50cc52a3632b8978950b3bec8868f8f1c3a0c1473c4a839efa4af2517ce471c9e1b1472449f98dba3c324e8c7911e1923961cd9428913f2bbc33e8b2a811f4ccc0478399055122264e884db13b104a609490f282b3056440d481f872e439c1f2479389c22732374ce431e220b3c7604669a20e2d92331ce790f2239d22efca2f2265088630286010cae181c32c85df0eea1db431787710c861ba440582208807))) (q (q (ReplayFast.packedGroup 6 0xde490d8bdd216600b43a083ff08fa12245c49227012a090479a8d2c9a17335c66d4bfd8c4e335c4a38cdb193217c45fe860d0c22337c67486c30cc21c7c3228d01910e2332672d37912161a2c4298c6308fa00a43678f8499af2f44669c6070f1e1e345174c9b8912214a646cac1157e1a6c5454bfd8f1e1e342f44bd1928e25ba517c6550bd104d63c78134928f28bc5fe871b0c5e18cc89882c3087248145e8894723ee33ac5a888f1990630fc0bd88f0991318b49144c6f8aee159425393790949312e6588b510886331a4a3c5650ae6251a517cc4b17a228bc4768cb4989728bc5e88b51185311146584bfd97a228bc46249fd86f627f25f8cc8d169a11146564bd1945e00d462593db22622f4441b8cb497a3312c898803527b60dcc614805d0ada017c0e1806117a22ff46378bf097fb10f466d4bd1945e312c898803527b607bc30681e906e630a402e856d00be070c2bb8565048212b4644843d19e62ef45fe8bd11719322641b8c9c98e32b0c7d94c4b8872312c0464c6f86e60df41408c33175a315c12d933c989730a402e856d145e1e3c2bb878d189631bc65a860718e217a2637cc2900be28bc5fa8061186e0dcc1bc8c6f06660c14193896a989730a40b382c300be01846258c6f187e3fc45fc4c6f945e10e42b28573106e320c90283ed2211312e6258cdb1852017451784390aee15b43039220989730a402e856d00be28bc2bb8c4b18de31c631684d698df0dcc2b681c3177a2ff40da894c98970dcc1be8c2900ba0184140878f0f1a17a430381e718ce3de4a294c29806a10e40444c279962336c220869c945f10e45178c26972f0df41b581e903de18341294aef84ba2a3a4e8cbbf0c26047c62189d116d52b0e2bb8565270a1b6c2554a2f978e30a421c844d1586107c64c8b6b0c261c6c7d9821b023e185c31b847d145e338c38d86170c262e5c32388f90d821b3c577938519bd2e5e0268fb308fa2dac10d88cd119623547a68b95172e30c633086c30cfd2e5e20f8b97199a4e145664b9798de2e5a517ca2f1892198436193e911f12b0e614841f0872326489892050e7e2b0a543cb5b167a0df41b98283150e2cfa614cbc7089610e4613d45d16a12f4624490ee978f336c5dfc607058d2a1e12e8a86976b233c42a83d305392e5e25d8bbe96cf1b5c32488cd11a23e444018b0117a601d45f84b0180461fba08fc78f0f1a047a192cc7b193a324430d8ca70c9a2344401917b17e2150c19242498f1e4e5c345824908fa2cd4014842480ff1e3c85f864d0d822b9c5778fd719a201fc67f4aef8f1e31a403f8c5e95cf1b943668c6c8fc3013c3f043258f1a1e2c31e83250ed12b8e21e8b8295a71e3c36086e50db22d3403f8b5695a31c6c3a985ef158631c422691988ea72b4422686490dca1d4a568cc5f195a18dc89e8cd0959b317c88d90b919a232b42648bb4958717b42f78d0119a631bc65f4a8d8be21e3417586110e8214442008f83245d2a163248fdd0cc52246621804d18ce33dc85c884510062b9c5c688910c2647f48238cb494ff18dc65a49d184361c6c0268c670c6e33dc4e88b8d049233cc3648bde93a31c6c31b8cf704360134633837d06d6027c1298bdf18de1b4c66542c78f1e1e34163403b80760904834490b8e16274241ec01d088a48bc48588d102ce200c41e920700ca2ee253bc01d003e2d9a4fcc3ef13f21b0c66f4a2f987630cc61b8c6f188927463c789d093f332c464c8ce30c6e1c6a4e8c243272d23e62f6935891db336c2228b50918b2d44658843f193122ee64c8447198d21a698d8c9a90cf12e467148658eb61512428c8510882111c6484851995a10f464a4837996210f464c481fa08e33023d5c17d20e11d4e3668c5b0c6e31b238dc78f0f1a184c2f447058c9a3f5c3728cff17ee334237bc78f0f1a1bdc2f486170c6e46947eb8ca28df333fc88b8c9e8def183430886f70c3e311462586d922dd1bde47c919b1a011ba630e861f186d1a7666f8b39198d19b661f8c6322362ee2334c5f10bde32922fac05b07e914ce029825b07e9138e30790f089471f0c95e449d8fae0d449e644758cf219f44ec4451873606a21fec62d0dea19721fac61f20550cf61cc82a507d109ee1e6937084bf0f0413d42178b620efc2a841f388e623b20efd44512ed056602f80330a6502de05b8efa81c31b4c5ef400b887208843b6862f0ee21974005800d01c2010401b81590cd2081410381df17d61c0c37b821708ea19b49e08fda82b31dc4373800b01c2010401b81590eda1dd402182f7007a006c00682210c5e10e432e81f3172e1c0c37b825104be393c19e8d5f1ab634d4167822514f90cf619e804f1e562f446f1433d9d2e399c34e8efe84bf1dc437381590eea44340c4c189123507ce0ac843903be107c886843703121d7c54289f083bf355c77d84431e1905666ab81791bc5038600586e70eea1db43b8815903e600cc01a81df23061d7c17b852f01c23b8c21c8f2b1bc6393c54282cf0a262c020efc0e11df5056600582210c5e10e432e86e70eea1db43b887030e2205640198031006a0bdc1288e4f1d56077c16682cf1bd5077e53e82251e450566110862f0872197437b87110e061b043738771016e097a005c2210c5e10e432e87710016077c0f98703044218bc21c865d0ee2002c0ef81f30dee) (ReplayFast.packedGroup 6 0x19a461b84e91fb119a602686630ffa1fec4038f4d26ae42e45d884bf19750a5e4a3837d06e61e2c01a84611796322465d8283191909264a3878f0f1a2efc1248c9d19e64de4306890b171a047c2f48c670052310c30b863719ee097425e829716a912f602691d8849312e468e8248852f115ca2e4249897a09243348c69052e3e0c2e74669928e1e3c3348cff272e12dc27b896e8cd3251c88b88cd1f22337c2e7c947259a12dc00d85ce897b251c1be8373193e328c62b860d023e30cc141825d11ee2a2c0268457168909264a38249052e1be4306811f0ded0a5e2f88947241231b2124cbbf128e1e3c2bb837f0ada15944668f91049231a49bc860d16ea047c80c8029185a109423e84090e0e1dfc54687868493232c7a6824919fe183408f8c49223612ec5e14249919a3e442f889470d9e0a5c55f845719be1834204824908fa008c1ff42978f1a0a5c31d868319bd0a5e36788cf10aa232c7a6821b06fa0dcc3c58651050612f46278f2104ba1c1c54882970f7a341a328c37d06e63eb47b444bd86fa0dac1b98283097a1c1c1298c450af209742e08b56897b251c61f878b04ba17045488a8b0f42115c5b044b78f1e12f2233c5770ada19d20f4c24115c607a47af80be88131e3c9fd43d58f1e18341218692805b00b46378947081232541ea8bd3243633ec64e861d0cd212dc5be9379193e1b5c32488cb119e402442a846718ae14c467282e90bba492410d829904b2411c8918fd3186514c662b836b06e62af463d4467881212dc5be9379193e0f545e9803f005a31bc1208b2908cd12de2048cfb193a0f545e9921b194a00fc0168c9518de107c25b8c572696327c24386d7158e1e4465486fd1b7112de04f8cfb08120f545e9921b007e00b44a3828d172e0ba425b821b044e4b3464f44b798f6329464a8c9d0c3a1b945da919a87ab00b42048c6f083e251c3c7836b0aca03cc1ea8c9f26f21834349868b16fa06c410d824318ae194464e8db90d821bc465484b70f16067c51644b78f7a40b414e43d581e600b42048c9518de251c3c7878d0f1619bc67d8c9d0c3a17b436b864911961b5455c8abf0cfa121c5408b7d04821c6429883d5207a329c25b8c328a63251c2b285730c22079c29888f519491b5667d86d48ceb364426744b7a0123d3486984b70e8e1d2445f8675159133ee0168607083e335e3c7878d0bd2326e3168db88ca31e3c3c686510bd12f4666f937910a52e0e81e8db895c709048494467805a31bc20f8947182209043038467157219f4540440988122b8a594c1e92126043c05f4ae3805a331a55ec3e307a62abc33e829c881300b4637841f0f1e10242418abd0c0e337c34586ef1b712b066f68cfe957b2f4436ac02d083e118a204c02d18de251c55c841f0f1e1e342318607145d0166308921b05d642cc3a0402d928e016436a802d1a1632646418ceb0bde18748cd88cd11963e447a6900915c62af45ee8b51081230fc7d591c917f1102602d90df225e12dc5fc82fd0a6a102255dd0951a4d09ce37f8272805b335c66d802d0be23262016c6d500b22aec4668f9100592af630e8ba687ab40243c7878d0bd218f48238c32805b251c1b583730f1632646418ceb19d2184490d8bdd0ed600b467883ff157a318c1f286e307aa2ad46968ab6957b15dc2b685650ae6242c64d4abb928e422236ac05919ae336c675861d0ede33a464c8cdb0be2251c3b98cf115762f745c18f91119a191436a86e319be242c6314abb99ca18343c88cde91eb2aec3998a968f570ba40c18627a792049a02cccd7083e2ca436088f500b2336c3d5846880b32ca4360862719ae251c66d8c990be22af45fc90bd00b12af664c8b290d82335c66d88f5128e15b420f87430ae61514313878b22ea2b0455e88cb0e923d348698aa7063a30fa64dccdf1822326a47acb290d82189c3a18cd7083e251c2b685731932336c2a28c830be223d43228c3f119a232c7c8900900b22fe40358cfb19b61b0432288cd0e861e2c5608abd0e8a1e1c44387070df6337c3308ce299f7251c1be836b0ada0dcc2b284f709f611a4a10803502fa3cd45ee8b8319d218448e381ed0f0e1f5c383871310d233ec7a24d279a4e2ada696caad09f6349e3dd8ab296532ca45e84bb386524012594cd271652335c20f8cdb1932338c2348d2d187e016c5d94d2d8f1e463c63186d909d24fec66f48f580b623d2693cb290c4e1d0c66b841f128e1e3c3c6856d0f1615cc66d8c990a8a338c23485f10f5619143c28ad5159e232c30887491e9a40f48698c3e8f5700d464c85f10c4e251c2b2857307da14a46748645119a232c7c8900915c601645ee8bf905d21eaa642cc430e860dcc1bc8c8506520c1c55542738f1e1e2c13993269a3b242c66f4bfd96ae242c59f4b29883e335c6858bfd1651339601f91f496531d0c4a3878b19e21e843658b2908d21dfc1f6878697fb342c3a1869719ae107c5fe86410bba189c4a3856d0ae632642a285f11a3a339466f86c30c8a23344658f91201201645fc806b063a3f045ee8b830ef233a2672c5f1128e1e3c2bb856d0aca15cc6724d1d9a1632642f88bfd0bba189c4a3878f0aee15b42b285731a3a4de4345885308fa00a490191a49a3b1d0c66b8785128e342c66f85671196402486e8bb9119a3e4464c85f117fa17743c6836b0aca)) (q (ReplayFast.packedGroup 6 0x7b2014c66f09b2001c38d91310c261e3c2bb837f0ada15940398029014a31c45618653242a11ac0f6c05920323f220eecb8d16e22e647438b78814b1364003871b014a2efc31b8718814b001c26c871b1936001c26c86130f1a2fa438c402980e61364003871b014a00a44e881ed049211ac0ee41ed8dbe1b1c633862d18d900a603984d9000e1c6c63881ed0d8e0ba4235863700510ba63168ce283db001c26c8ac3242a016463880a50e36184c0f68bbf049318b401141ed80e61e3c2bb837f0ada1594235811f2032321467e40a58dae02940eec947157d0766672910a814b190c03984d9000e1c6c214846a80b3001c30980430aca15cc1f5402d99ca14b2014c6d70d8e33da011c4d91b71001e00384d9014a01647b4806f05de029402c811f0bd607745df8029000e251c0168c9d18ce008c24183ff0dbe0762016c1dd0052001c4a386d7005a2c047c888cd0c9900b600381dd0dae029402c811f0bd62efc01484d918de00b44a381ed064a0fd432441ed800e00a462b81dd0dae029402c811f0bd63da412c8f8f128e447418f8ca70c36470c5b3821b049101660ee80a5177e00a4003894700b20ba436b85ed03da315c6198533009a2eb447f84c9194507b600381dd128e00a40528bbf05d21b5c0f6405983ba02945df8029000e251c02c82e9993a310c01185f7090601349a683fe80b30774014800709b231bc4a3878f0f161b5c2f6834118662f0417488cb04b23d3402c848716fa304401d85dd0c222eb46528b9519461afc37e879119510d0600381dd0dae00a44a381ed96023e444668bc1187d07a630f86e51509077666f8059014a2efc014800709b231bc4a3878d26f218341ea8409096e1a0c08f863703ba12145c68b9316ea2dc42f8866a83bb0294306811f000e136463783d5177e00a44a38c9d084a315c0ee8c32826b097425e4059805201cc0528bbf000e1364236800709b231bc4a38ab88053001c26c80290c0e2efc66b4029800e00b44a3805919222d2465a8029196e120c36b8135170207648b84135826a00d400384d918de15940f44135800e00b46488cb5005232dc01a84d918de251c1b5856518b604d45c081ed186e12bc5d8805d07c907b600384d91b72001c26c8466826b1b5c2f883411b1e04d465d8d91176100a60168c910be2001c26c8c6f128e4de420484b717021b0410d8029090a45c44428f91101223349ab8bb1026a364465d86190c8904d6374881680b3016409a81ed084a337c00384d918de1e3c3c693790c1a10242f486c10c2e18dc40b8b92884b1e3c3c68c9f194618341fdc6370bd107b600384d918de251c36681ed193e18341ea84b7023e315c10d8c3304ba470a0f6c619000e1b344a385f10c8a23347c891710aee15b42b2857317a104d602c800709b231bc3c7837d0f1a0dcc6798c9d26f218341ea8b8d023e17a46338485188618dc67b828304ba266202cc059026a336c0f68c9887eb233c42a853083db001c03184d903da3da41fa82efa22209c417743f583da0fd408f861119d10fd60f6811f0c2215cc2b28529000e120c36b84d918de338c01a83f50a262f743d58c6306d60dcc64183e307a62aba1facf690d662caa0f6c007128e30fc30f84830dae07b209ac00709b231bc4a38b45090604d20f6d19d23a2233a09ac46d157101660038947026a2d545a2861903da2cfc1fa8b3500b245c21fac0070d2e1364637803b05dd07b60038135168a120c36386970cde1364637828d0e322b1a09ac0070d8e1a5c33784d918de251c01a8cdb026a0a3438c81ed09062b1a0f6c28d0bda018c363869706fa0dac1b9856503da0f941438bad1ed214cc61943e5812a4154042801902023cd20f6c28d0cde0df41b5825316fa121c1138aea826b336c30c80070d8e198426c8c6f128e318c09a85671196233c46c889d03da2eb401d8b7d090e13920f6c69f04b209947b48c32826b04d43088cdb000e120c30c85ed128e33a40f683fb00b33e4402c41ed8c3217b433089470ace2fbc466413599b600d400386c70d2e19bc26c8c6f128e1e3c3c685e903da04d41208c570e32120c2148b26826b00d40f6821b0bda001c4a3813516fa121c2b39349186104d601a81ed043618642f68007128e120c61888d500b323348ce4007826a331c003802d07ca32d41fa8059197e1e443be8cc287eb00b46698607128e1e3c3c685e918fe0dcc1bc862f0c6633045d98c3687cb2f1c09ac02d026a32c2174c04d07e904d609a8867198d01663c68058852f09742e04135998e001c4a386c302690926174924883df096412e8f69167904d64bc84f112dd02960168cb0800f00b41248c91196e4de45c08029026a32d44858c5b014a32ec3678007169251bc10d860d006a07bc4a3836b06e61e2c88b88cd119e3e4442a8425268611f45d8840900ba1c1ca2d8085198613ec55d834f07c902960038b4928de086c9bc8b81005204d465a85f1128e1bcc204847d084a22147c88809119a4d5c5d88d91245e30da003d379170200a409a8cb51216316c30689470f1a001c88b8cbb0de610249b6847d186e10944418662800f17c49bc8b810052251c46688d11f22201c40185cf080201f403c821b0a22059c003804b014a2fd40ce80f927862f5a09ac90b18b64de45c0860d128e1e3c09a870308fa4e5c10d82971692) (q (ReplayFast.packedGroup 6 0x9262af8f3483db186447c41dd873243ea0eccef7087e3b7a0c9ce89087e3a4a09bc5b50af504d62d6857a82170e5c24e40e1806231ca06ecea90a6e37d2052c3190625022e36f81930bb219fa03fc0fb01ee289a03ec64f153501d6025807480f7013c010903080f317cc3244075804205cc03d405b8736215a02cc3930cf2160c3cd40438a564a7c296402d8932182420a85230a3a1c1c82f85c509f9008e33293e30d15007e0178400800f007c66380072262008c309804325bd008e00380230c2633942b285730a5a010c7dd4023800e008c014c0430c263eea011cc83000e008c202844f08b611741b5913106f20bd40858117197a1c6c014802d0db6336c5a8863d0f1601640b98ce9196230fc5c48bf90bde20f202cc9f7140227a43ae875b0f120e544f889fb0f6e1c4c584943113fd00b6003871b005218f431a802308b611744a3802d11222d52016c0070046117438d80290c7a18d422786170c26251c016807f11963d3402c8c3719764d1462d4059800e1c6c30b89470fc100b61a08b488053001c011845b0059008e003913106d60de417a81170e36184c5b5894706fa4e3c8ab82530052336c02d8fc9000e2dac9c7837d06d6184c8ab8253011a0a344a38d1300461c4c003871b0c6a2dac9c7837d06d6184c8ab8253051a251c5fe805916b5016e66d8c871f921e2431a8713191601663618abe8053001c898836b06f20bd408b8b6b271e0df4309915704a61c6c4a3871119060de41b9862f0c660ca43c582e9154e27d46468339053e2ab2011cb6117fa1e445ae401f800e1c6c00f863b09b207b200fc01f004600a43218007005b3f24898401f8046007c00386130aca15cc1f6802c8047007c26c80070c261e3c3c6854d170613640038613003e15346dc84d9000e48545618613003e153401480230e3644c45b589470ada1e2c2b986350a8a32c466f8c63187e33ac34486e500b62b3c7ac8ad50e92320c1a38aaa8053007c003802908be336a014c01f05de001c8988043240a016426c85770ada01d408b802880eb0dac1bc873f05e9016600392051f66007c309857307da0762014d01f0115007e01180070c2600a403e8ce5014a016400f8bbf13a24e14679401f800e1c6c30b8947196e32d45eb93850c5a18cc00f8c5b197604d461b4059814a001c309807d19ca44c417580290046136438d861716d6086c4a3878f0f1a016465b8cbf17ae4e142f7801f18b61b940f48753186e233c468903d10aa200c65d8299268601d412c8bb117ea0c74976405980fa13640038059000e184c08f8c3f000e1c6c31b8ae722620294309811f0ada15943c7857706fe406403e82eb0052008c26c8617128e013412480791006234456840a5800e00a40118b6b04361c6c4a38b5716924e145df8637167e2d545738b5b03de470a03ec029000e1c6c309878f0aee0dfc2b683730aca0de4052807d16922d0408f90190c6e2cf41948b5f060e2a1a03ec0a50052001c5b5821b0e36184c4a3878f0f1a01f4319863f207a32d462d8c7f19762b9c5da8fd680fb0294014800716d6086c38d807d13a232d462d8c370c5a01340708cba80fb02940148023000e1c6c30b8947026e4de403e8b8118b631fc61b801d0dca12f40268f5904ba330431a8cba80fb190c01180070e36185c5b5821b0c26010c4a3878f0aee0dfc2b683730aca0de480c863706522b9c06e807d18a6322c09a8c2e80fb07746168705119e234442a8803053a50e403e41dd809a3d6463a8bdf1a0904de0038b6b04361c6c65b8c69188a18dc4fc804d17be33fa014c02309b2001c38d841f005231c436d938516ae2e3c09b8c5119fd04de316846a80b32b0c02c92148053107c26c878f000e1e343098b83000e1c6c3098029026e2cfc56986d316aa18b45ad41378052008c4a381dd0dca1b4c1ea8cff18924de409b832487ab001c38d89470c5a33cc6219379026e2e320eec023000e1c6c30b894718d24de48f48b748053318c4a380070e3600a40ee80230c2e0f54316863519e64de406e902487ab30fc01180070c262dac4a3878f0f1a37b467f8cf7145e3ecc3448abe83bb107c26c8c9b16a900a64a3802903ba0d0659f8b3d1bda2d6a0eec023128e013c0ee91b900f200741929379158231a2192cb751bda2e4a0eec023188a31249bc8c5116e100a63218023000e1c6c4a386350052013c0ee8c4526f2037490941dd800e013c38d863500460924027894703ba198a124c643000e184c4a3801f01ba4de47908be11eb2339464341dd928e449206ec0070c26251c00e8a7719ca0772014c0070e3618d48988947167a2d7c02d8f5916820bac5ae91a91751008e26c80070e36185c30989470aee15b43378029014a09240118b550dae17b406e8b49099a18e48d08b3c81bb2cfc1be8373023e18dc59e871916b60a0c5774023800e2dac337837d06d6029412984d900460bbc003871b2262010c2bb856d06f215cc26786bb00ba025406e80851f7e515c18fd04101e1008e01182ef800e114ca2e4249800e1364124871a814b1364003871b014a09265df8c9a814b13642b685650b96029400391310db613645619215183e31c438d836b0ada0dcc1bc805908d6504c7e4875d0eb65084a11805d038627f20f6c6351b71029600384d91586485489886130f1e15dc1bf856d0aca) (ReplayFast.packedGroup 6 0x2ec424d906880f320dc01b86e9051a001c2bb856d0aca15cc60b8c3f03d21b6432388cd119627bc7a69217171619b4429825900ba01e20fbc5cf106d07a634e883683c3001402b8cf10ef21dcc11181e9119640240f0881f189d07865a8800703d2233446589ef1e9a07846098c37242e446c40c8b8117622fd4018805d229d07868d38c3e83bf485c5b84057800a007402b828d0ca201ee5a88c2912dd00160028c6280af3f8c02b807b12dd015e03090ce800b33c400e863503be0f843898773044a187c4b78057000a2d4202bc61f088a00842258cb1193212e46718057172a04f625d8bb880af20fc7a689ef1196078447c821b26b6337a002c08d02ce06040c182ad055e096410d8057107e210c4f782fb03c2000400d8005005640e45f38bc5173606d4185813c80af2e2c0fb805700a62fd425d8b9e844b33c400e87730df225bc2b68573187e089447686f719610896030808d0302433c03dc07b106d077e3bc8222803b25bc37c8cdb19e2007463183e10ada0dcc06088bb044a00dc8a8855103bd08962b685650b95088e00385f30bde308a0f4d22f0c96186c62740c196a211346634087a42e187c99b401d803a15dc2b68fff010e42d400e408b8aca15cc8c5407b8ada15cc8a1854916c901e62b683730e05007604386f919e2001c00e808b018201e472191451836307459d8c13009e417400d88d280f301ec5f88079119a232c4f790091faa00040109123169101e68cc8ccd195a1b6430e807880f7332c6798b55196a17e4221807a81830a342e7878f0c161a343788db881170a342e780070f1e022c30582e70d1a1b0437880c11c862cec6098b6d18a23082060c223171a2cd49068b8081170a3400380c104ba022c60e8cf3111e32da045c25d044e00f400382250dbe306c609804f11a5007604386f919e2001c00e808b04ba07a460d822519e509760038b3b044a2d5a0f4c28d19e21be4043801d011647c4060c62d1999022e00e8007011603047218ccd169a17cc01086d91faa27bc46686470c361292060c08b051a173c12e408b83d200740038c1b199633cc5aa86df0bf200840f08831106a3d3446b885505320964060847d21c633dc2648bbd011612aa060c03d051a173c1b58417097a2ef4034809516a6030225ec25904b612ae7b48c4283d3007414685cf0aee1594255822703d2332c6799355171907a600e828d0b9e07a4113825d930a11345a84227800e09741138c1c84bb08941118b8e83d3107c14680071c8633345a68b850db2485c366883104b23d340f48f69187507a60268acc803b0a342e780070f1e1e3430582e70d1a1a4c36086f128fa17d400e8e43170a334461d825d0d990076146837d06e60a0c00e8007167a300c624872d16e10076003861f0c6e07a459d8c2116da113412e801d097907a62f9822303d22cd231bca8114f6113412e8b5a8beb001c60d8b55171a33dc62182232681173e003837d06d6093417385ce810f021c299c6f919b5021e0438cc6894b1dcc66a424f8aee15b42b2857310a5021e678824f0406021a223c0391e8d080e223896e810f1b940038c0f0be6080c10d822316fa12946198087168a07a6226802103d1021e6198007181e17cc1b58565006222ec2998bad00ba021c84181831e6912960038c0f0406088c5be91f127662d12101c007181e1b941018b45089a00848e28fd484070df4146836b000e12941268c0f0be61b9401885f519464ecc6198203228e32422fac37d051a0dac003824d00621bc431b91330be918de018878f0ada0dcc3c586bf004618dc847805d0e07021ca12906c8beb30cc0038c0f0be60a341be837304b20a042648c9110a217d2252c8bb1501093e37c84a5193a22ec0038c0f193e08941be828d06d6093c54044a58aca15dc252828d0df2001c66f85f70e0a185438887190db21c0c721862d005e4ce2381c719000e111c3818c168e33001c1be828d06d6093c3c7878d1836332c11284830dbe2b84575843b0e3229fc2f447118f1e1e3430b85e88e0b1de467847038db217dc017822523791be63be8cf0844f089c5b646f796ca44742a446f38c1e047a36dc2cf152d03a60748f6f0dab0d8c79a46d3872a028c48446cd84462cca181c62f0606197203fcdb31a1a05a468a407d80fe01f2363c01111bd122636384891b02120c6bb4489890e122476946c79e0a361c2428eda8d13138433fc3d5175d194e1dd86528ceb0d0c7e3466b8b422eba334c3bf0679198e3dd92c88ca70d0c8f2464f8fae196c3c34649877a0a8c1f146458736204231cc67b17a918d60038c168c5b001c721822518bd173e1be85ce86270c4c34545fb8b12140407d8e7e8bdb1f5c02d45d9a85e4b9a2e7c007049d17061cd83e28a9b0f042a645679112137c3c9454d8f9e2172298c7c922bd148e1e6828889f71cfc60244e5a57e17ea25bc77b0a5d10961cb8424895f0f3498f44a3981219dc48188970919127615a83c71179119e48787f3236614f222dc3892551113e1c78f71170d10a629b8e18884b0ad41a182f488130ad41a183bb064d0ffe1df92da87eb23f45c343ed878e36b21f5c5a109450f9607e8dcc87ab3f7c2e143418b2613ac7fb4325897e174218cc29f1ee50c4e79c868c85df1d043c440dd81ba3a4a175c5ab0a8d0ba61df921c853b16c4129c5950b99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3262d98427019113ee27d8fb30d49173e15a834505e915e692f87408a67162440942e78792459a14bc7cd0b5e1d5c14b92cb0ba2158417344c9879209ca25ec595259512ae147900e894b1edc94b4217873616546f882171e69112e2dd84479e8a491c5a943fb8a16054c2a44017802e0054a384217842e07a45bb4327884e0b6a185c20f0156034c97242fb86a6061a173c4b90a890a662d787d307821ec214bc5b50f5909ce2d891671e8e154212ec4ef0ba1093e2ca925a83f31ae4370404d8042013490781f8844f1ee43e38ab6844b2ad43de8ad4840b47bc38f883111de1d320f7c083010200620f4c095088d07867a28363035d04f63ac8a3e825f19941fd40498092478a08fc4eb22b10306280859f0a75029e1bc836b000e0bc43a0408b8b564552043c5b50e4501d61a38fc680af3d744e0402d8a02007e2c48e7e803b00dc20b4009814e0cac1004005803e007402b8005000e0dac1bc8c17190617cc0048cb1211223344f78ff517ba461c0974009800e305c002801f003a00241b58379023e183c097401f803a002402b8005000e305c6418c99003e047c04387fd119a022c8868bf900ea00b2045c007182e17cc9b38cea810f001c60b802f0be63e444f78b91018e078c04381e0803f001c60b85f30f1a32c45dd9089058607844668f9113de007c5c880c70a221d04043c6090cfa337a00ec00900ae001400e88371932112c016c02d16a1007600280570012320c00e85ef010e047c3058cdf005a001c60b80c116a212e40108ce323de18647da88f8810f190c658861d11da11046138cc7010e27bc466864711f21b64671827318c5021e658864311da001c0458c16803b0074641402d96ca3e3c046814f0bbd007600e8b51000e305c674802d117620dc31f811f097218246718cdf0c321b0c330808711b627bc045d0732766093a043c0610d3e0964102402d800e305c2f986430f1e1e343079187023e40f42f48bdd184e338c30b8ff50d864cda00ec445089633a465886f31931002602b800519e200244b780c1187e320c00e8b51000e0df42bb837f06d615b42b283790ae6112c60b8ce91932183c8c3802d22ae0bc45ee8cdf04aa214c166822914f900765a8800706f20dac39782f3088a305c658802103c247bc1138831221a3d3486f8bf88013007467880870e26001402b896f117600dc0458159230e0224003856d0ae6018c02e854703d20022045c0371ff60232043c005000e015c678801d011605641b9836b07c61b0409e808719060f4c6038c2d179a17cc30f93371fe9021e003837906d60bc41b98aa5152a0ca43b58086827b0dac2b28f35000e0de400282f106e60f8c678878b027a2adc54a8a23010e0e3c2c7872f0f321f5447d8ab31e7a4c6c0e98b0913e64c7c558413d85fa0dac2b28f35000e0de4178837307c6320c19a8a1f0faa0754554408b86e60de4193896b190630fc1828bf8803b015c0028cf1011618d400e800706f20dac0ac82f1190630fc5ee8ff5059a20c47a6813d060e1dac675413d987e0dcc1bc90d31962443419489a2803b18d43c7856d06e60de41938c83187e2fe418290df107e3e444f78ff517ba461c64c802f018e086c9d38cdf0fde331c2a8896f003a20dc0da813c8117001c60b800500ae33c40f786430f16320c0f08785221a32c45dd8c99006e400c0b3817d01162f748c683d106821f720f7c00500ae07bc4b7822509720dcc1bc8327000e0dac179878b190630fc5fc81e119c6187c0b883051fe62c1434d8b02844b018c85a88ba83df00140f4cc8303c230fc6588bf902e23fc202bc00519e2336c3bb81e900ad07860f08c8280af336c67881ef0e1e015c3b880050eee08941bc800706d60bcc113c37906e60ca46418c3f26ba33aa112c00706f20dac179837d0aee0dcc2b28633276647549bf865d04aa0cac3028159095a021c66f81f783ee2b6c56c41f78cfa19e4586405796a2336c0f78cf1000a1c3c3bb805709b218d40fb8c4b0892230464c41f7800e0de41b5812f85e6320c36d8ce880af001c60b870f0eee0c0c02b86050cba18cc6418ce919d60b3c4784057800e0de41b5870f0eee0bcc3c785650ae614a40fb860126c61a2c02b88c508fa086c47a812f194907de2b9870f0eee1594294800706f20dac1798c83198e33a4010878b059e17f48f788f515462a8454d8831118a1cc425c8cdf19c619c434c41ef99b60014678800706d60de40f7877705e507be678800519b607bc0fb8c6307a6320a0fbc37306d60f8c54a41ef8eee07a60038c83182e07861678ce8810f001c0438c0b18460b445e4408797ca0b3c1698bce80f318cc8ea40578e021a3200ec67914d100162998057000a01e400e8cf10ef21dcc111896f185233ac61f84b90c36338c36790b1052d01e602b8005003a33c4043807883bf25844a481c5125d021e25c80070ef21dcc11181e10af207bc0ef8b99189e021c61241df897207bc11180070c36191c46681e913de077c60141ef8d9e338a0f4c223119a232c4f78f4d2236001c12791cd09762e8a0f0c223051a0df41b98283167a2d7c5ad8b5d0c3e1b3c0f7871f0c8e2a3c46688870e0e19845ab4079800a015c146801d19e207840fb877904462d4441b86e909b2001c01b8b3900f2304c61b8cb70db2191c46688cb13de3d3490b911b1702) (ReplayFast.packedGroup 6 0x33945464b0185664b02577cb77097e41e2575c59506420e844638f3500262352573c1ad0d5e1f2c1b1900686430e841904ae386aa3dea570d08b11d12b6e3358ad99efa2e1a18fc0ab0ac20c7c0a24ad585464a32324c3550c912a9e2dd85570b3613dc8bf8aa703c1223e1ce8197056a051c1e2932320a6515c4474ad386aa1f3c047423f846e08fc1c048eb821e061a457c10d01621142437c7d924c51a7e34f88dd10dd1cd639a88eb115d0af63c682bc899316542644ad18ec64aac7d74acf8b121ccc3ce43138c020c4a566cf0528c23b4a561d2190fca458a2efc39f15610a1e1d0844a81ab0a8410783a10792065c5ec8c5523761a9c14385df01aa033c5618f62959311ec9804ac78ed630aa561c56506ed2b063e48b1c957f0edc9df4abda4c231f2467c8cf0f312aee26c8a978f962a5a55cc3c10f9e4b6a55bc5a10f8a4b8247ac7cf11e90806976820100d644d2559c69b25c1128632984a10ce92ac62ca8df11e6a00e44394aad8cf2212a439c3c510e602548b34819a47a3d7c971810f0ac202ac820881906da03c40a24aab8faa2d62553c0ad20811c5644187149537196c7ba4a97a12e1abc3a787550d06084c32b871495231f347cb4a8da26214ba545c29f06a20b8a543c3890f8e0a4c7f34a8581920012540c60f0829109639f842494ff1d6c3a885e894fb2fa47104a7b88e6306253bc42708e613a49164a41828202ac0f74a3f8b6610c4432854b260609aa4fcc3bf0b6e27e41744a3d82962822448c1a502360dcc0f48b5300d222420e1c5b72652070a517c4e91991288e1df835520fe47ca50fc503019211cc7cd81e91fd528462198a09815a02cc00c4a0188660b6a4ffc1ad06c64c7a263c60f083a131c3a049fb812a06148578031003123160f7818c90af1e943d387430d2e23121b9c5b70a0616640ca81bd1e8a078499483732231101ea058463080e2fa227bc0d110ad10b622a847309da1e3400284f72662101421649f983d215424fbd23d063527d604d88fe93db1f5c1528e3693d3052408782fa93a34b241478f6091c3142c0a9810711c11aa63548086928f0efc8f9490b879232ac0dd490983e6141c18d48ff9f4243aa47cc39b077e111a47bc7d707fd23d61ff823891e316ac85b48efa6524622476c0050af5237e1e691f291b7106439648d989b23fda264c3a11e6e02ac79a80b10991235e20b8415001a300246ac10102891bd62ca83a11e6e07a479a4509884e0b6c62091970a12142c37a941d17d2103c18d48d38ac20b6a468c561064d233e397879b0cde3032465c47b08c611ac01b9328918b109c8749230917f1d5c85048bd8b263e9a45dc3051cc9228633b9080913b164482848918b6e4a42447c2b5068e4e1c5f591e491131cbc38648858926421c7e244798fde16640ca842708f11f863f785b30b3206542818545214211e6219800520d611e423d87e0910701a47ba48738b624e442a8449989325182433c3872015215e2dd84730b360c6c074837306d615447a38f3481d30654074857a90ab0c6c9b2485398560f1c9ce86c6824300640908127015650a2428c3a1035d210e107828a907b0db47bb483783ca022241ac5ad09d62282419c833106a27b407e8a10906b03dc07d8a40906728f450480f91615199633293ba903f00c402e9055118e31da112c227044918be317822121d9078e169904303c5199e30486670bd120764e18943038e256a0d5c1a903560d8c40cc55f0aa1205e419827e90271d5c6154809876e3d223d9d0e728b20bda134c20d04d115be1b8856f0f65201e40a87dc8ffb160c93d8b868e27165482c871305391fee34b92308fc31cdc3f047ef8a0616cc21888648fcf164494e47e18b323e847a140f59f1e03d23d8c7d524b5014602880930fcd092612485508c0f08a49228607230618c422c865d255a084a326c4390c99114e01b806308a60222282c50503e51eb611093d28f5719f492a4793802200340b0470f868e1c3a27bc59709ed029e3c680a68da7163436943ff872e0ffa3c8c33720b51afe2c886be8cd71efc335477b8b2217e23a9c0331c7d0fee2db83fa8e8f0e649e545f5879617d200bc011002d19d61dd86748e5b1644936449d868e1272391c5a91bad04f63e6813c8453181c9ec40598f8a016210fc229043d0a6e1c8829a84c309941304267875e099a38dd2471941098e1d7826283ff0f0c0ff471987162072388cc3923b51c3e1e193948e0b16944394703a8c2324a1bbc39f28f5084e5f48212856f0ddc15b46f9868e44da37bcb7f22751bce1a994128de3140c19346e9825a0c9a372c3c10f9e0a220d3c1a703191b8615990628dbf3fdc0a493210976152a36dc34d20ad1b363dd8b08864b1f34061832510291b0e15993ec8a63160c29846c1825a14ea35fc5ab0b911ae62d087a68b0f160c3dd870c84fb09f42c344f789ee30d234ec4ef20f11a6634c8d3902ee343a34cc17b02ea37220b4c16902de05d46da41699a1e05a468c407f9b6601fc0b88d188d2716b492f468d82f605bc70046718cfa2b92336c903120e21343fc93bd06ba0f6a328c3f10945192e1b58f348c8f165482846378b5a4962316c591259518762c885c88c33359c71a45f98b5a13bc2e4430f85660c3a2fac6b10f6917be23a89870cee26322efccab050d02ee009800d0175)) (q (ReplayFast.packedGroup 6 0x38e25a5c03722d92d262228f1a8d6b00d430a40af863602ba2fac199271902be2fa80af0031103e42f8c2b063612fc35a81f9081e195423144e789ce251449580f713552cd659a896896670cd44dc4b1d938a2e1c4d24b1786e62142582cb0517412c1e2b091c0960b4a7c1864a3f8a060b6a2fac5f500311f8e17c876f05e10b8600382e08ecf0eb41db8c468bb702ac2ed46598636142c88782da8cab195432c85e88ecb1dc42a54687800e09522fad04f08ed176e0589328885f15cc2a243eb8ac602720a1c14d02850dce0558b04867b05342a3806303090cae58b8b87160d0c662db83c91e8a15440a98caa836f4a3c4a440cf839224d201fc03f019e408a0abc5030b2e1f8a067c03f1e72055c45780cf1496498c3db8f7b053e0ef410783a10dca2a2c3eb90ff0ee6132c261882d150e06dc1dc838f181223ec4138f3d0f4e1a5c51f8c6a836f00fc79c8157115e033c52592630fae2a1c26f8a8b105a1b942658f7b0ef21edc3fe838f12ba140c2cc83190a52027c1f784a282af033c0db87b724c61f240ab930d139506de0678ae3074206b479c81b7067a0cac0e789c9138a270c4d284df0b461ff2195c03f12ae00fc19e8953074206b44ae80cf170e1af448288a511f63cf41d081ad007e257479c895b0642033c26589630d620fac4b7874306162e9434342d98866152a150c019085e1dcc2ed41b78742033c32481b7007e0e8406785f5039e272c1dc8f39138606b44e284cb067a0dcc4d241b7807e255c01f83a1019e17d44b181ad12ba3ce44ad84cb05420c84107833d12a60e243998b8711f624044828f3d10b622941f587430d6225bc16c842f12aa053c1e1834d270206dc19546b189b63fa22fac2a1041e16d41e586b10bea1d9c3b28c6a836f0ac40db42d986420e841d982b30f4a1d0c21781b71e6a06a42b0855f015615240a1c143003106de1d080f302020b6400c81db01560932067c03f019e06dc58e8b33150e1efc37284c296670774594c7bb09852c760db80cf251e1b944fb4adb8f761f1453c4a8792c207344974a1792a2073448f41b7807e06dc2f348af925207344ad482d924208e60e68952836f033c4578239019e2dbc79c86e5251e06dc59989e0836f00fc06786e5251e132c79c81b7133226444cf826b89be1ff20dbc0cf06aa1ba401f8b6f0dca4a3c50b84cb115e3ce41da826b15b620b454381b70acd2b6e489890525d22e1c4d84a87914a3fa20dbc1b70156176a374c1430202061a0dbc8af08a2214408085610ac6176c108809d018a1ba40db426b876a00fc2658f39135e279c5c388fb120a3cf44528b250f4e1d0c34b8ba504d6159c7f4426ba142109c2ed8561165209aa50bc95d12a2254c4b18adb12c1215e82783808bb700640f792fe819f033c3e480cf0f6e055c4e580870f8a1abc4e440cf807e292c1908239074200fc52581ad1e72033c2ed85b510ae073c4ae895b12a2254c4b0829309be2a1ca0a86970ece255242bcf391386033c4e484df007e255c2d189a50742292c0d687fd1389176e067803f1e72176c0e7895b12c625444a98961070a0a4c26f92b08d0f10bc00c45db819e00fc52583a1035a26544e289a512ae272c4e48ad925d1033e01f8a4b074206b479c93070996033c4e581cf12c5033e2ed81cf075a25744ad8953170e23ec79e80cf09b2136c42b89588bb726544e189c5134a255c1da8373970e23ec79e80cf09b2136c42b89c0867b0c8411ccf5f0d0e4b8c2b080ab003203c60a68a00819f16843fe403f832e16dc9928b1d07423ce407883c9041e3d142a880cf265202c491e81a910a200fc2b2824d04aa0e04150924b246d03c658e80f1077e176c3db833d06e608e44fbc7bb0f8a279a2edcb630b6e23e42ed8a1705d24c9437289e1137e1b0c4fb89b0942f23d449845db942e16dc1748f3911f2160c99289ed13ee176c599c99b13aa26ac4ef838f286219aa2edc5a1168a2ccc2ed8990968b26dc36189a88bb7168459985db135d2cce36187fd09be26f250bcb63123522463dd87c5142d0dce4fb82e881e32ccc07887b706e6075c3e1852312610dce3db81570a46272a0abc79f167103c65998b1d1e722d140eb89290b0203c49928923074216dc7a281bd06e60dbc0a9815712562b2400c80b1247a06a4490873301e60acc19a92a081e327dc490889112563ce44948581264a248c19a80f091230e842cc885111223cd2078d32512460acc1d085b70e664a840798f350352158405580b106364ca4078836d0aa12d164928b45264a26cc2db8f45037a0dcc1b789c515924ca491e86c313492d1699289b3124a0e8406b89f716a626945a0c9c50d870cdc361437396960dca59fc4f110ad2cf6470923d25ba0c6c0ab93291677413c56449f791c227da59cc7c90f76272a59ac33512d52cce58e8321164d2cae19093210292152c1fd909b00d2158400c8b29812a2142593d31f06da4c840a480d1028a235497c45db8cd6137c1ea426f84de176a58ecb1d28cd14262788508963b2d8c49a8b0d83a6246a585c015001a049a313c0330c4d2c16058801884930f2410783a1064209244858cab20824c2c7a24249827e04041244b03877e21763eb885c958f1cec87c81f9158d2a362f0915a89eb164c2e284f511d918363c187890c5e0c0a18cc29f041e0e6418c824d0c1a) (ReplayFast.packedGroup 6 0xfc2f681cd150e132c174894e8bdb09a41bd85ed14951b0e96489808a4724cc051894e87f33f9452b42e989be3f92134c3f90dca09a429182e91331148e13489da85d309a41fc88af12520ba406293250b6e16840e98943119623e410689d50f762d1447b89d90df611e6148880884d309a44d0826908f22e8c01f85a1133e25f43df8fe484d311e41fc85230d860ba40628931007e24bc3358911109e09a448e46c389861eec2d0852308f200fc48e8b97150d148e23c89f707f211e450385230ff616dc47c82e9264a0efc01f8b4d171617bc4f089bf120a1554361809f1362217c5bc47fb8f760edc2d082e9073600fc2f78c5d0ac61fec26f8bd512c91fee01f85a116aa263447d8f3d1fca1e9c26c87fb0acd148e29184c28aab160445288750aa9148e3dd81cd08f200fc5438523129d281e23c8a071262168401f891d072623544974b9789be18e2503c1d306f64c9449e803f129224dc4a583af0d360a4455b452389be1a6c291447988f20fe44c2891f039a25444d085b7264a23e43dd899313361b0c501c8f71321261648f855b83a624e223cc55b08f21eec49844798ab60fe43eb8b9707fe4c942db803f175223e423c89850b4224c24c2cbb3130a280c3fe8a06975324741068393259224c44918921122e23ec1db82b3031e21aa2adc3f90fae2e5c99281b3007e16040e98ba90f76156c4c74bb18f76252a5d4c1d307f21f5c5cb83ff264a16dc0d9803f0b022ea447c84791762156c2d08bb3a8923f925d8c98112fe1b0c4c44ba983a60fe45cb87d707fe4c9401f893b127a24dc4a5838f05660ebc106866311f633b44354b97807e0fe45d484c30f7616845cb896f09b63f9448e4ba9807e0fe42c081cd12c6253c26586630f7624144528b9712de136c2e14ba389be267a57fc7bb0f8a2bfa2adc20d07f2252c4b189bf1b4a0e4c2db83af06a223e44d8855b13c12e5e5cb8479a35611e24c2c4db13092e7e106925c88f3109c27890d9228211e25cbc75f16bd2dce5ae8be896bf0d2c3274b55a59226325a6d2c9131d2d069648a5a91d7252c051898e9193137c49743f987f223240eb892891ab1ee4a19409da09e027227ac7b709e9207e40f90a8881f043446a43f988fa103a176c7c707f104261d0810881ef0e3407b42e185da0b823c6c34f11d510be2b6842e84d30a4413445058f1a1412578c3ab16991aa63e586a895730e5c55c466d870e19b23f5c7c716e500962d6802480fb059c03e440f9192103c26d81d7124e103c26c88c903ae137c49787eb1495232e01f89869193270c20788c909b62702464ca4b081e13643f589c909be270a3f5c4270cb643643f58b5f11911fae2db84270cb6133c46593a887f319dca0743dd8ebe0f721fbc3f907ee1faa13ec20d04f9274638f873489570e1c255487187122742207c40f1495148e1c982911fcd103e207803f16721ab2207d325081e148a2adc733066e0acc07d855a84fb0e440c782b304f9217e1cf81190351201e33b8af08df727644ed869b13311ab632c81d71386272ca3a89828cb324c448e947512510fae7a2836f07d60782284d2ad1879103e40384270a12103a23cd1f92751103e5258807084e11e42d981970df6103c2a38baf0d5a15442b085730ed60db41b193b70cb1103e2df8479100e1bec95681530fba109c3ab840e900f11e45aa8b9710e11bee2df880688f311e437d885f0a134364278850923f245048cb485f8b6611e437d940b0b7e1f743ab88bf0d5a142c207881514951bee3db84790b661bec5a0885f0a8e140c5d44b41972e1bec43893070f6e065c5cf84d9096a2d025cdc38f15ad2d06002803f2656501c2c18ba3168121c601f85bf09fa2e6a37dca4b08f216cc01f85bf102a3d143ee836310e21bec26b82ff176121c62d98f4506c611e401f8871099e2ec623d8c652655142632d850921b12ebe3b9854a975b1dcc8744b9b8ace2e6a23cc7b708f22ea601f945316812e8e83a85a10b8622e447e8b1d03ae447c48f4b9f972e00fc951447988f24caa5cdc691176e2e662f78e9c96832e644d989a5168224925ccc1d7123e248c490941512552e5e01f82a697271eec4bd4b8f87662e3a36dc6db22552e4601b841c971f0edc4c948578e52215a5c6c78f27412e2e4f384df13b52e260a1832695970b3c56541378f1604da53ac60127ad284e50981cd14e904260848372970b00dc019852a9707017c03192909703109c4384b7d8ed614b25bcc5b30aa2054c18d4633870218cc39485488a27144c75348658ac2157c4324b758eb6088432e45d5806e175206fc5dd01bd15d62ba86328bcb179432e4b71a3ce152a3f8c1990fe12db6928825085df1c841774b6b896615ea5b3d34703512d866ea8d4902d6383a564c40b08d129fe836806505b11e76a0f946b024d18ce2b993f30701027600c8373013908461088ac887bb29fc3949052846f001c1cc823707b908267ca87710c6608242a542d79f021e7207bc2b301ee0b5a591c7c90f8a272258ac7c90f761f145914b11962a2c4c1f88b1096bf118c01b846a96bb1cf432b878896b70524990945705f5079e0f381f88a1313c47b2850896ab02340484703882a183c3814b4d875a0e9c53545139b7e144c74444cd88e613b4266440789da16cc213865b080e29da284c4f1084e16cc284932901a2))) (q (q (ReplayFast.packedGroup 6 0x27b65448d4893d7010420c491180da057229ed4610a790aee1a687de820b0aec082929a91f32afc48648e5869a436a255c2912455070e23d81c2870f0e1c255487d875a21f2454c2b3066a418a448c2b527611ed604f92e2878f0f1c7e391e519721ed2441c4dd21592156277885490f7165497b449195de1242382c20d0e0921d67be909090ab109c41dd065213920b61c7839513d51ec62ca87b08fb719f43ed92c88ff748e496447db982a240a255c4ab259d1efe34d85d8895721ec25547af8b52235239bc88309a519a63ed86688df316c492f46af907627c2338c367042a319229ed21504a911fe48b80a312390fde1b98f3687db162c17641d78b7a0f34864924722f905460a883ed03ae270a1f6c3ed037623d423f41e38bfa078a0ddc15113b605440eb89c302a21eec2d0826903761cdc4ba89b716121e440998749121e26a43f98b7f1ed62752143cf7d00b106ee0dd815108fe1cdc3dd83f71f320efc2d089992122243447e8059130e16ec14393650aa227540688b210bf648f44d441bb82a206ec4ec44e5961204cc50341bb837605444ed41bb8f76075c0a884e5163206ec58788f70a7906ee1348151165e17ec59683ed04d214f44f68875037514f60a88a1289cb0fb40a884e5138623dc45744e582a209a44ba89a90f2226dc43a89c288ff054445743ed8e6e05460a883ed08fe2c8a24ec94b0f7e252223fc47f07da054424e88f513ed12761f6815103a61f144a4447f87da05443e28a86888f22a429e43f9872e49d21f6c1510f6e0fb43d78a4b0fa20fb60a883f9088e0fb459c81510f6e09a41cd83ff24ea25d40dd87bb1362263c33889e083770e6c1df859911ca317438881ba889723ec23f8900888f05440e98bb087f305443db83ed0cd22ce21f6cb2902a3075c0a842bf8eb212741f68cb9185507763e584e482a3077415f83f902a209a44ba859f18b2112a1fcc15111ea0fdc2cf815103a624dc7f284df0fa2252215fc269039a077415f8a6d0b3e05441fc84df14de1abc53687cb1f9a057c53381331c390afe0a88ab904d205444ba859f0fa21be2118c4df24f5079e099813112a907760a8858104d207340ee823126562dfc91e897512ae27142cf83cd0b7a20548649247025a31644e484df0cee170c45b88b9114e23f45d587950e861cbc18d80d118560afc0f38c4c846307740e6815104d24cac1d08975134a255c1e685bd088e17ec4e241dd82a209a455c81dd0ff607740e9858112ea24ec4a4859f04611fee4ba859f11ea1be62c08a87105a08c626f927b27d505460eb815082c30dd41b382f482a305844e5823102a209a40b08b1f08951ab67cc89948897260c17489c8846308c40a8826902c225d40e68b1f12ae112c4d2839f16fe271421586ad11f6136479e88a70b763e64584899513660edc1e287a71e8a154434b8c5d025a419420f80c088970584134897502a208c40e689570f2226cc1e286ad0bf6136426d89c5138216ec32d92471e8a1544068939101c223fa0a8c26902c225d40e68b1f046205440ca858112ae272426f85c3116e22e479e88fd161219ac4d989950df20a1c58e415184d205444ba41558fe2049a0a8c1cd12ae1fec4d280d5132a0edc2dd81510f4a243c5bf87f3138a112c7b541518e861d244d98347056a0f148f291eb02aa05449c8831b16751fee0e689570f2217ec4d989c5050f0f14143444b825a04cc2a883c5136508c6995816182c21fec13489750b3e263c11889b11fca2e2c3eb83ff098508c6134823112ea0e6c26183bf08951fee134823112ea167c2c084c30ff62e2c4f385c3117223f433b93eb0f2a26c43978351247a005c2dd8854889717ec22589e090bf08dc17947fb93da130a118c1d3129505863fd826912ea179c1df88f9122217bc4488b7f14ae137c5078b55131a16ec7cc8011001a217c48183930aa2267c0b0809f109a083479d828d0461295e2d085810b8622dc45c8f3d11fa2d543358f991fca25f2488c5e711ee09a44ba8a570bce0efc1cd87d724ea244252bcb090f222434a23897e9223268c2fd844b13711b0e45b88b91e7a23f458486c291f309a44ba85e70b4216044f688f916fe48f450785c315162442507c3bf0b42137c4ef85bb0a024d942a880d1025a4e444de8b09140f1d24959491196fe0e6c0ca88b711723cf44028b090cea3cec1a182b51b4a2d9c11b80f305e61cbc7b6899b0cd6277a47cc26912ea179c4f68891877e0e6c2d085811122170c7cc88f89123137c44848f9917223f445b8f3d11f2267c9f5899091f319ac448c9af0bf6112c4ef4675937a19ac4c946538ca619d4363806b20fa4e6a43ac39b25a91fee3fd83f706f616840e989371fca4b2426d84df11f63e644a089491e7a261458483b7127a1e943a18b5e8ff71fec43a84df03a6252243ac7fb06f616842c085c3116e3cf40e989490cd63e642ad47fb854a0e641bd83bf24f90fde134897481c7038c1fb47ef86762a62134c28904d23e64457473783a6250a35ec5430efd19661c3838512fd0a261348f9905121fec48c45ed8fde1cda144c7fb04d2073c2f686590f6e0a2450687bf261a283a144c269077a1edc14488908cb309a435e85ed0ff600fc46486588ff709a43fd87b7039a292c1bd805b261a2b6a427c7bb12c5202633e8a5a8ff71fec35e82688ff7) (ReplayFast.packedGroup 6 0x79401d82d1157208044d08e25021e11443dd8999013e0bd4947803f04562e8c4cf897505d2264a17ac2d1040225447128999157226843dd85a312fa09ec5d18fe485d319dc366855512250b464a881cf13290afe3e282e8856f13b41a992ad16e63e4a13dc39706a6043c42e835f08a108f62c1805909c249ea115cf5f0aca043c0ca834f072e0eec15a8645047e0332100c951039224e20f2c03b142d0026004840883af0f54584403b83ca00ec1158991040226545b1897504f623dc1e3888f047a267c4d0899313321b347be81d6847b0d6c1e3888f11ee09ec1df92ef0f6e2d8c4ba834f146e28e451a8a3b0cee1b3448688fd201a431c4a3423184622282100c995077e2d8c97789750f6e167c13d83c7111e17044d0899b13261404584874908cd079601d899103ca08f401d82b7040206ec48f4201923e2bfc4cf820112fa3ce42ad42019342016447d8f3d0ab60e5c340820112ea0ae65848992856f2ae40f2423d8076280c0f242018d1e31f20f2c03b045626520ebc7c5114104be34d8117841a11e201dc03b12d102be39582c0812316ec1cd88b309ee4d9201dc03b012209ec048803b28ce0d4c08792e3284e237a053c73d03f1024601d8ab9007616f41e6878b032e4cac40a90c9248e0e7c9ff80d104d2333c0d48091057e48f48a9944f047a075c62687e30ef22002048c5bd0e220d1c18840678522163a01dc22b0076019c048897b077e4bbc3db88f706a60f1c4a38fc30e5e25e4934866a812300ec115809113962c54053803f12ea223c03389c9136619ac3a4890f0fe6243447e803f12ea0e741a985bf0fba10d47ab89c50e5e2eac7e1812d22a604ba053cb1500ce260c4e48f670cd5024611589cb0f7608ac01d80670b760d4c048803f073a223c4ba80a7138a26cc3a48b09121a243c47e87f31eae2eac397812d1f8606f48a9945705e9029e1ce8353022e429c39f80af0de640d47e184fb06da0ae42788a7c81230edc1a9818f0456260c1c8820d014e02445ad89750b763d4c4d98b09121a23f43f4858705621cbc3d9803523e60d8c17a810302fa4b72053c98316b625d42dd80a7138610ac47d8f531e7a2c244d940a796b625d410683910b760edc1a9818f1ea626cc3a48b09121a243c47e87e90fe6420433782d1138a14045d58539025a0c04184841f037a39746c984cc80cf019c1ad8a2d06b60efc9778b63069e0e5c0cb85bf078e223c1008531128e16ec007801102263f0c0f28f45206a1ce439f876b0eee0bc40c680a70a1e16749f282b7221e2fcc26286410ccd14c647b8b63077e4bbc3db888f0a62243447e834f128e044c7e181e5016a1cbc5f9866f201917061a783bf022e1cfc3ff8f5517fe22d49238088878f23dc1df82a91ef10d6e1a78f5f1c4a043c97188190abe0f1c9b2406780ce24fa097c2f502064b72033c353021e4b8c033942722a5019e1cf835310324eb201dcb0d045600ec3db83ff04562c3459c803b8076249401d81510b824cac1ad86a5025e16840a8897516fe31f44e2850109ca26cc1e2834700cd1aae484882a8d4b00ec2e0932b02a22724335890d11fa3ce402c89828b8300ec4e5412fa55a23842db812e80770e5c1a886ab122e1a0435283bf0b820e5c2dd93650aa2491c0688ccf08a200ec066917c8d570efc0a88abd12691a961df8abc8d031a04134468f877e0d0c033c06726390a1e4a48937050e19aa342c94900b224da340c59b22c227e40d742d189da11cc2dd819708220b4441587152251115622a800509d2287c378458f8b421a6c33d86ea88231aac239850517d24cc420893608a6319ac4de8b09148d14b60829234895700c4841446d8e922c2492b8baa8457075499a822b132224e43e48e2513d23d7c40c899912ea157c4be92c90b3e3d4c47d89931fca3cf45d18b0918b22682115d335045625a440c94648457075499a8389045625fc49d87c908da26c46708aa713522cd4438446d8f920ea42d08aa71352235433e92c9135e23ec48189051e7a21344529305013e20a498489a313561b343588975167e269a115d33507a20d4c11594651c4a043c9718f5f0b06157c23683c71e8911b6971809f1c4a0db41e68b9d131e41d44ed872f26ed08ae99a835307a216fc3cf85a10f8612ac5ad897528ca043c9718f5f013e157c7a9822b0d8611b41558bb70fba1a44263c5ef1d6d11b67af92e3073e06b42c183530a5a1ce49a984c70b864ed426c914d20ca42a454d846d289114b65ce937d22a508ae1c49455130e26dc10686cd121a22b447e822b207614c2255ce2528c910d61a9873f0de640a43c4878305724f3a057c4ed0b760d4c0cb81170d4a429c39f8597116a14b42829035000e02bc4848e3d086a084a202c9e1161226e21e3d0a903190bb693d82ec85a3196c39f8597080a33243bf84630d021a1480c412f89da0c6c16890e5211e1a1409743118eb20f1a168c59b0b6e11cc18d868f1422133a0f8cdc3059a0b4471481f11d6903ae1c583b501d502660cb878b079a030c40088150132432216ac5a902761d2418842cb8b1e0e2c05184ab259223ec482886b0fee0b2a164c2b3071621e4164885905a912ae33e80a327324b22164c87710f221ac47e8796858b050443f422d871e4c5a075c20d0cf203ac162821f095503ae42482c9273e08b204cc09901d5)) (q (ReplayFast.packedGroup 6 0x229c451851509b203041f7843b0636107ca34808308c9042e4a2810b1052252c7cc803b16c625d45c388fb1e7a2c2449e410b81c6042c4ba931f074a05249908087127616845c387330ffa23ec48084d91e7a228c3d2874321360fec583823509fe145428b83ef01e627ec253410b81c620a40858b09121a23f47cc8b87007502f6584890d11fa1a12053cabf243d021e2c182c3014e021c1448f991495021e04382c3019d021e0ab8e25058602f404392e3276a412c0878353112214d412540bd82ae38949718f5f0abe1584087839f06a60c440c68031215202f410a8187086a4ab40eb815706220d4c0878187086a4b8c712904b031a42a47af8563014e16fc348835317b61adc35d850902c1075e9d680f506da11e414041138226020c0c641b38b3e075c0854157814e0b0c067931a821726cc0ea893c81c7252c0ea89ca814f0b0c07182891f320b0c0718289077a0e5c053894f06f606541a88ab902160b8c1f3896312c20a341c9867900b223ec4818f3d109a055c4ba86cd12aa102415a876b05e6082a0abc0591206213447d8f3d06f609a47c5809f11d20d7435c869716fe0b0c144826906ee11cc06c930e81c70b0c06780a70586408c0878451013e09ec071815703c9038e811827b157238940878451276a3d7c2af8561069e0e5c05383bd05c60c4423b93ad051a063417d8375215200c404480f505161a5c071849d036629e44de847d0b420ecc8bc41b387263d02071ca5d14aa296c52c83b3156d033e7cc803a814f0b0c0d985a3039a073c05380cf01c60a2450283cb1ad6282c15f91811419038e06781cf03b62dfc4e281db0366033c05381cf0b46038c1a98f5f0ac2043c6b589c32592241445286b112de22fc0c388910869038e06781cf1305015609d85010b46064426f86770b8615542ae88b711722414238846f104e229c44a8c09201a0ec45d5853b110612341ac87310fda1d2c02a80e283b7076c067cab9014f073c0e680cf124a130c06784c507724b8c04f8f5f0ac20d4c0878b7f036635ac1cf81cf0b4606444e289c31306198c05388fb120a265479e88a506222c9435889b30e8625bc25490a112e913160e789ca8987033c0edc1b32635033e0e685a303660b0c0678b7f03b60a240858a87098624741c9867900b208f42ec890512de1a5c452830906ee13a406c8bfa86130c242e141db819e06cc16181db010e14d423b41db819e043c2288e2504f617bc04f8f5f0abe15841a8839703660ef4171831108ee4eb4146818d05f60dd485480f505161a5c26283b925ce243445688fd098e08bc0ed888905ed131e4658ab7131913164f3898f1716276c1c98fe6895304ec236449d89b22e0223ecb4114e511e614586fd16ba1a9a188c10f073e065415a83c30622173a23bc353021e114471293b5209622440b2878c868b201c5764161868a043c1cf93af262a05841b6803524863f442ee91d723aa0abc359828a868b043c1cf82b5068a4eba233c4e9119d115601e929e848b01949d2404f809e09145d34435a5c6389482593b502c910c658c8b091625102615a83970ca50f1e2398a2e876b11544ba43778b361a541bb42f3800e0bca1afc4431de50d6e6aa8d190a6e3512188d02f0e1d0c2646489288603474c17ac2f50d921b3c78942f59e3a1b6478a42ed92d62c244bd42b79dc214dc70342b1842a11da144c08705a200ec5258ab9072e0a2429a837b09862dfc49585830f760ac43eb9275125a11b449142b18f760dec2cf8a872396243448988fd114a01642e1891d11923ce445742918f92137c17642898b7e27f45258ab903760e5c0e6859f16fe258c144895d109e1f5c280927509ca2552144c96106f63ce414842878bc217743b440c98f1616e426a408792ea021c168803b01920a1c01f847d051209ec8114287850e07241da819108fa0a241a78397007e1b94158810f25c627dc04f82b7014e263215bc03f04662592158c49d129224dc033894a814f08340534287807e1b9456d896109be132c4a7863912c5029e96483930cfa029a0abc94f04662582064c08705a200ec06482b103920a1c0ab8943007e09ea143c1c90dca0adc71281c9007e0a1a15bc9d91286232c3da823282af389401f834f02ad0a1e143894a8193021c168803b0562256c372803f069e38940ab803f12c22b6c064896f129e045e265823c819300fc0648a77018a1a5c4a784cb022e258a0abc7d716ba055c95685b309da101c15b8be928d64da4266841b08624cc425442b18076179a148c94f1f16027c119c20d05222b8402c4087810e25d2053c8fb120621ac42682b11c5e08ca043c2f5014e0b4401d80870f92021c18081cf04d24c6c01f92e3129e027c3ed4087810e2ce40438a710602255c98d83b5010e46b401f842b1396271447d89051e7a229459f86b113810c064e181cf12b507e604f8a7a83630d1c9f34087a55a1f2c3ab86a9010e1a8c28485e90cae1dfa053c03b03621f1456087b7255a35ac1348353162a021c0538760836325d401d81b11392073c4b041b185a200ec1808d6b263609a41a982930b7e043c01f82ab0d2207e40d887dd098d07e62df84fd0ace3a620d8c757073e4ab445f8fcf0ac215c40fc81b119ea2f6a180c03b12ae168c17a803f13060afc4e142f5807635aa174c67907261efa168c99103cb) (q (ReplayFast.packedGroup 6 0x23ec2a6857f010e099c4b382e912f5099e1aa86e91e7a0e4c2a68191073606541de897b0b66109c1dc8b250e12502c3a1896b058210bc1598cb2805b00b415f80f322c2166c4b84261810e25a20edc09f046625420d9c0671299045e0a08067010e092c1cd811710ba1f5c946864907760a344b4838b0a9a0d540ed89750db63b346768e7912d6259c4a6897b04c20c1410682670e45045e0d9824b010e019c0a0854d12de045c1aa86e9032a0014265827b170e08f43fe88fb13ce159c79e85b30b363e2c504847325ce15eca089388822f045c4d741b380ce0504125854d0bc625d4043896f04ee08f401681b301e620bc4ec427b847a258213bc96f047a26ba125c0672045087e4b081c9129107ae4a981c9127506ce26d8fe482af044428180a721d505060339444820b1ccc5c3901d0a3503860a08104818316041484099869a50ac1e182c50031019e04c8f990182019a04cc06718b2055c03383cd013206cc26c856703d6044440a930923e642a401e80e1096e06320f5c157017e02640d98567010e019c1e6881501ae03447cf91f3010607aa10ac1f11d09082e01e852f0ef228a20d9c09900ce055c7cc82ab176e06ca0f5c40d0a5e488c02241b38d2216fc5cc83cd23e6205427e84bf252641fa0abc09900ce051e0cb85bd0a0a0f3456383cd041647ca08ec14727a1019e033824b023a0264033897513fe05243788157286a51a20abc09900ce25d428185b70292151c83793210976514c1538e98823b019c04c81970769029e0888599213214ac39d811c80cf019c04c80a726124ed40d683651b2a0d8c0888b6f1f324524007803d006228a4297877928a60a9c75540a7954e019e4b2897b0366063c0ab80bf00ce021c0f580a701461f5c6c440a793520efc1aa928d0fae0a8c99980a706ca0aea053c9b7014e26620f5c1b302ae038c0ea89c3085623ec79e8b09105226ca0f2d07f128d06ce0ab89431296198c47d8f3d0365055e4b2806702ae25ec0f284d9077e160c0438355251a1f5c14682a3266600ec0f583650fbe2e3c49a818f1d9a393c10f8967041a0a6a0f2c06702ae02640cb808706aa4a343eb82a3266600ec1b585bb09da104441589091d8207ac72181151bb5055e043806701c6055c49f89a5031e16ec8528f53132a029c10a415782ae13640438b9b0b0602640cb81d50366243447e870d119e1cbc002820b0b76104435541b396123e920abc5830132055c386872f041606cc0a383c50a59055e2c1859f24f504be7cc8938811f19dc56e406780ce0264984809f16de023c097815713b226344e487db1f32267a0abc099035a0e0c2cf8157130e23547cc897c82af02642f79309013e06b41c18b6f0b3e212c7cc882900762edc4ca8157132504be04c9309013e279c4c782331f322682033c5bb011e167c7cc8f53007604bc0c7838d03ca09ec033898d133e029c4de40679f3200ec1c6859f0132019c46a897c80cf137c7cc85bb1ea62e3c033867b03aa2654511827684f7261c37d89990e0a26da0f2c9e7131e031411989a0825f252c4a4893712862e5c49c40c591d6276a047caa7011e167c0f283bf0b763e644148f45137e03144c089bd025e264a13bc59f17aa08f44cb41e583ca023c2dd8f53042b07544d941e59f4a023e7cc803b011e02640f28355128e41fc2c2859f12de25ec4bc868912cd07960ea818f01c627244c18719132902f615483e8811f02642cb85bb1f3200ec05e83bf06aa251c923800f0826082c51480312632023c471876b143a28b40f28a2a817b02f4071420b822a104c29741e58e921a6c68187191435042e1c281568133026408588f51f322a9c62c8bb7055606ae34885ef1d45042e0858f99007606ac04c89e1131227544cd85a1071623544ef8b03138a21c44148b3283573e640f28975013200469908149164e004408689fb03550796414803b03b72e1c47d8f3d05d9042e55380998216076c670809913123e6401d820b031e27544dc81e51335082e4a2809983b612bc7cc803b04ee3e640ed810b14860264060c7d115a5026604c80c083b7021c1058989128a063c0ea89ab138a2d8c4ba8f9903b5082e085820b1f3200ec10a8b6304ef25d40b0c50102c108560ea808701c6260c4d289c30b763e647a9899513661d9c13e420b8416085449f824b96c625d210ac20b127e20a41df85bb0aa204b44a5846d1279082e043893b126e3e6449c828f1052505449e41e5841a0ebc16541d7851e055e19a887c8217160c043810b031e07540ab8ce103ae26244d589c513720e441598ce11372205406287cf2516030c14682770d2e0d844cd41d78216055c257897503aa021c28081e50fa2075a0f2c4af010e04fc4ba850103af05844d24157821607540c7808702ae075c4c489ab138a2d8c4ba8ad503b7266c41489e1137223e420241d78216075c0ea818f010e038c58e8983134a0e5447d80fd003e14044ba932520de26cc3b38b9f1329055e08581d5031e021c0ab8989135627844e289df16c625d47cc882913361c644dc415782160754043815703af2d8c4ba85011f3200ec0b0c0fd003d055e0718b1d1392168447d8f3d21221ab2085c9450216055c3e88099810e0e8c3e5809882af030409fcf9915a5030625789750a02167c864813f025a2054043893b0d0a23ec48087330ffa) (ReplayFast.packedGroup 6 0x25d42cf85830a0212a449e88110692348c152821f212213844868941100a23f45c381eb056a044c05080f30206145c02d872f0336217a050c2b50732348c1a48811019a061c0c682370296028205ac13f002e252c016803f12ea167c2c1928f0cfe087a033c13f005a0e6401f8975002e252c4998067102224f436684a9121a251447e813f005a0e641aa928f07c6087c1b693eb04ee07aa033c3b7007e25d42cf813f051a0a94559821e80ab08e408780b5027e00b40878055251e04fc0168f391f4600fc4ba859f002e2e2c03389d912b609844ea84a9121a26dc47e822b170e26a2033c13f005a3ce400b8b8b1f4600fc4ba859f0b06137c4ef89610a020644254811d0419015609f802d021e4a3c09f802d1e7200fc4ba859f0b06005c02a89d907aa098202ac13f005a3e8c087803f12ea167c00b811505a201544ef89e112ba26ac33b88d50d360edc115928706b226e416a825b0f51015609f802d1f460454168810f007e25d42cf85830b8622dc79e80552122019c0644055827e00b401f8975021e160c00b89e712c626c411592e300aa030208ac13f005a00fc4ba859f002e0e3c12f89df13c223544cd410f927e04fc0168f391f4600fc4ba859f0b06005c4e589c51386140411c8957032212a44d9811509b627041a6811d134a043c97181871482063208ecb870e66112a08ac13f005a00fc4ba8fa3138a140479c89c30742167c2c1825f0b86269445b88b9021e4b8c43688fd0b9e027c397848b09021e52067c13f12a624643c88954819304fc58486748183005c4df40b5827e2b8c016408788e6021a048c0910365021e2cb8399077e065c2dd89470a0a154408a80b50826047425690b3047501660a88931002f04fc00b80cf010e077400b813f019e1f2c077808723020db484b83530eaa1d3c8248212802f032409f80cf010e01642df803f10d225d479c80170b3e073c4ad80c112c1005e2df8869027e021c52592e30156027c01f89750b3e3ce41ce81d30b06043c4e489c5138619dc26f85c30aaa0d4c45c8905112a1e54441872f12de005c46240cf828e032606480ce828f032402c89a5039e254a074c3ed136d03260648059265603a462c8233027e01640748ce10192075449e8335074e25242c1838f1e0e24e41499415254e251433b8147128508ce09f805901d212bc4ba823302c227144e4859f028e08c44e1425f8b3e04fc3fe423380b2032449f40e98192016498d40c9819203a411c933481d3016409f80e914963e8c01641d3835a292a074c059027e03a401f802d149503a60648059027e25d42cf80e91496073c016895d15761ff2074c05912ea04fc0748233149503a62cf80c9027e073c4ad896104d62572064c059027e03242da803f03a600b42cd8a4b079a432440a92471026054c504919301d2140c4fa40e9827e00b41618fc5097e3fe2064c05912ea16e412f83cd0472205492380d1019223fc07480b309ed03a60a88924819325d412f8c59102a432411c83cd0b7206543c582690b363ce423980c909ee03a438d850f0e4e02cc4298a8d27f909a60a8891a84bf167c02c813f149600b479c8fa3138627143fe84d909be2a5c4e44239827e0a4401642339e7200b20fcc9df052a26220e9c13f04d200fc0164059a5a207e401d85bd032e01640b3813f02a21e2c3e786e511ea473c12f8975130a1d0c2cf81d30bf624f44a283af02660c3c154886283f301640b380ef047201640fc81d302a2073479c893283f304fc02c81510fa21b944ba85fb0b3e04fc15181cd129e254413d895d046607e44ac42a3839a258202cc0591235015604f8054841b26f4033c22b135d016694a82a311ea04fc016891f054600ec15f813f005a021c416891d046611fc119809f00b223ec106813f122e24a40c793f912464c944ba816100ce24ac53d8926857f04fc01687d1125d0aee09f802d123204fc01685830b46247454380590466241404f88a51f160c22151c7cf0fa20f04151839b01790a8e09f802d06f50a461518101081e0a44009837285470c848f9836d074206a418f8f34852316ec0868101081e0c6c1f5413f827e2e4a0e4c59f0b42285209fc13f05222c8a09fc1c911ea0a4409f82a2855322ac63c81f285471f144a481d3125d04fe0e48291027d07263e281c88537017c0ae41c9852216fc0e4854d150d0a463e8937328890a261c58288851f35f40cf8dd085131ccc33e82d6814f029c984428185de17943a042318b0a08c213eca6307da298213bc39d0de5099e2858b88849719dc19a92a6847f23f41f641058b12041211ec7b905d107be90c853c83c7162496141c9843e278a0ddc007047d03be1618288815f03bc05741b382ce06ea0a8c16702a1050624b8884822f1ee4958402b8056078a033c59f047900b60a0802d16de092a02dc1ef1e960062016c96512e600b408b857f0282019c04390d10fae1cbc0d9839b10ba016c69183a512ce25a44a6896b07261e641068191202106ce08b802d028243443eb808706aa196c17786110e5e15fc1e8806702ce0e4c3cc8901114606cc4ba86e5080e15fc1c990d10e5e1e6447d8f3d06aa193c3a181eb04ce2c940e4894a84cf24cc412895a836715fc2808ecd1e36393c8c68516805b06cc1258117005a25e2130c9db21222662016c1410b4609840168975170e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c26483a1118e3e8c79a80f301c2018402e896d15e203040748697050a0a3407140e98b4a02d43d340e180763e8c066859507423cd40798f37013e231c00d84c90f6e019c25e818b12da2bc4070828d0182038e08580c881c32bc40968595048a1a5c07085a50f4e243448788fd10c2208407489bc81c323641c289d313b6279c32889e0819f0cac5c393eb16350336323803a819326e459a844e818326fc59a81e313c1019e01d8067252d02d648688fd170e25ca053c58b13a9016601d87b70c8e001402c406780761edc1a6801b0c8e0d04002804f00b204447d181630319016600d803b069a013c1a085951fee16b4323853500b2019a027d1631be214340868101009d019e01d8595003619c41a683c30a6a065482593b51036063408681a51fc20af494140598b5a0f0c2ca81950742083c46382bd070200540fe80d90a1e2dac41e404f80320d94458403f871e0f6c22d85530591006e01d92fd0036264401d9281007e169401d859525fa006c4d2838906824a744d488d5135d00fe01d84bd25fa006c4d8402da4721e6200dc02d00b2085c575859515562edc5ac87b7097a006c01f9277154e013c03381ad02224c241b181c1276a0254854820b23e5019e57e810b15e9013e57c804f149e2bda027caf316122bea01fc059005a12f4033801b0b2a2d645558aa70c8e013c1c789e10b4a00fa047c89f0cf219dc574404f835a04449848363276a206c8f9818d007a1de4297401b80b216540168b590f6e1ccc280851100ce14d4047859516b21edc3238005154e2b0c10b8aab176e0aac8ac92770b6206540b391631e6a4ed41b181c1037e47cc40f84bb096a006c07692ed009d02868c48551010f0d8c62e404f9a66396474a8e8f0c5610fc0274059802e267400b808700b20e3c0168c5913ca1ef441489bb05660cd43a481d704c6262c47d8fa3014d021e00b8059005a2c0c4e34059802e00b404380a113c601644f240a7970e2772050caa719c2024600b83a9071e278c4eb89bb0f8e0a4c2c5824a810f021c00b89e3138e27943dc91cb16de24341fa89dc810f005c2a689c680cf0a440164059802e0a4c3e0810b105226ea016c02d258e005c043895e805b021c01683d1058601640888091097a458c7d180a1013e292415580a714ca298c529810b0cf2297c1a68067031a09f4348803103e219b2053c11122c6027c25e80a11f460e3c4b18961129e16945564059810e01644a840a18f8e1ef453c4059810e024425e896312ba129402c89608123005c4af4087810e024405380b4812300b41e88087016a3e8c1558bb70222458c25e80910a6a26843de810b1326019c05040b5802e2674048c087005a024405a80a78faa3d6c12985d10ad213e405340b5810e00b40488fa307a20aac5db811122c614d41a080a080cf0444033916281430b0c34885ef209633d49da8d9b036a37e40b2834d031a00c410a40918122005c088838f15ce27943de8fa32612262c04f81d70fb626ec4eb8067869a019a048c01713c6005c14987c703223e8c984898b013e03ac33c8386810f00ec252808713361ccc2c48b871202228c28086470682265ca028998810f00ec2ca80870b4e0e3c0488341253a00fa048c595253a00b41e88091176e0aac1a081aa812314042ca83a11e6a023e079801e810f005c25e8976805b00ec963802c80cf038451e818680b71624399880511fa14cc28c8481159d015633c808e805b0154016895712a225845b792f112ba258c2d290910f722b62016c055005a267c4ca839b16de4bc44cd89a10f722e1c3ec88fb1a463cf415c402d8b4e0154940802c807f277c4f088d513a900b602a838f005a272446a803f138501665c385a510e9015600b838f138e26744af89e316de169c2a689dd13ca1ccc2c490910f72499201fc341002e271a01dc01712ed00b625e89ca802f00b499a8016805b00b4a328016805b08e4a218017802e2c3402a4017802e04fc016928f00aa0674a33401780b63e6402d8067027e005c01683992532015401f897500760584161808712e5005e09f802d00aa00fc4ba859f002e267c1188998802f25e400b806706aa016c09f802d00aa00fc4ba803b02c2167c1ca858511aa01644ea81e51399005e033813f005a0e6402d929900aa00fc4ba803b02c20b0c00b89e1010e015400b813f005a00fc4ba89e70b3e08c44ed4067827e0154016803f12ea016c01d81610b3e0e542c2819d002e038c4ca89c9138a19ac46a8059121a270ca3488fd08cd016e810805480b3167c09f868880ab24d402a80591f32179a02cc96d00aa016400b805a80b3005c48d81b30b3645841cd88b300b203bc0ca813f00ce073400b896325aa033a033c97508e616cc21681270f3a2a142fa4059802e016402dc0911235016600b8a8700b206cc0e68f391f16076c4a74059950e03bc00b891f057600fc79c81c9115e016446a838f12410156087805500b63e64087805500b600ec1c782c3027e00b41cc858300ce243447e8b870f3625149479299129219dc043894280cf04fc00b894b00b600b401f89750d9a3e9202dc13f005a2b8c09f820100ce00b44a180b500b625140db84d9027e005c4a5802d007e25d42cf8583212213844868941078e23f4467866f071e403464081ea80b702d409f8933002e252c0168399007e) (ReplayFast.packedGroup 6 0x16dc2a880d1013a00047cc817320ca171c27980bc82e700ec41a91670b6e1544068809d0002055e3ec80e7807616dc2e6409d8b2a1bd46324001807620ec01d85b702e6215492393251f32065c1c08011106a246c29a8157011615140a4857528f2015c0bb82e101ce43d43c28209013a000475c8ac51d7500060bd8d1f02f634946aa8629000105de046869882af065c01d85b70aa2459c25a84f302e6215499283810022246c2a0857b0b8e023434c80e702ad04de09b81771d723b0c21e8eba826f37446ee843d1b99030e01d81971856030c2a09067096a171c09b4173807621549928f99032e0e0441a80110b6e015c046835705ba0b7c878906709e60ab40a2877d0eea05220a2c9b5028a50f20a4c88b0b9905163818bb68253382c75d81731a89035e1d0940280234c840d481490316061c01980d1028a099ca2b80d71f3e004409441a9829206a458386df007506a63b98149264200ec92d85d10ac212ec16d41938b5242420c8c4411a9905e6226835e82db15848da41658e3e09ba0b1ce651cee14dc6f9416186c642ea0abc78306061e220a8c5632321053e5838ff6825b165400d812c824f140c28581268297064c6974045848601120a3c7b724b504fe3ec83fe825b496c4ba41238b264b1208ec11d1b6e38140bc8d1a823b04746e5816b1a7504760b9816d1a2104561a286790cfa2cc2089c6791461044633b867914b1043e4048a72821b28cc33e8a44821704c40998a6882070cdc159873324e504066e181751a6103be10b803a81db12c42bd40eb88be406a000c3070e3e08143a6800111e6211c82640a786de4f740534017802e226a056c0ad1e8503a61ca838f1275038e54a8a9915422a8c54e83ed0b4a2a0a04ac09527c9038605d881a819f1f940208ad0819316ac45e409b8b62459c04d82728183035c068831b16a623fc1d0904a816b1b8c36e86d11db23b6c4068edc814f0d8c880409f8b2a2f8a04ccee328c23c8a00cc01b12ea00ec2d585950b9a1edc7fb84d90f6212f403386590682191c008847502ae2b0c05a809915e226a44d589af1362254c4d3858b18120fc414a85a9047a23ec25192a713223cf404f8333257a458c28686e90e86043400c40998d2211d432c8099075a029c4ec89bd12c2277c2c58b55066a0acc0c888fb089e087414440a7852a029c19a80c0814f113c05392a681830a5406440b5803625d4323875f069a23949c09285021a022204cc9db01c6258c4f089d3029e1c241f88e0909760262043c01b12ea4c84043931e815b2e342f6409d83b2354a04cc1b51b3d0246088830d26122e8422a8557030a464c056814280e3126c90c406993da01a478184491db101a6226812280cf006c4ba804f00b321ec01d404f80e2231c00d8975029a16ac2ca85cd0642013c7fb8f390faa004c00a82a100ce01a434b8743032a0e8410780590f6e001431983a51e6a03cc79b809f09b212f40d6809101c2030405a87a2812326944e289c3139227041c7865080e3013c00d897500e21d5c1d081ad04921d0c00b89ad138e27944af89dd0f7a2b645924071803625d4027832100cf0c2c5d2801982860b6400c405986420e843af814f01322c1c05581ae809f0a4400d8975009e1d7c3ab83cf00ce1ec400d8975009e1d7c3ab83cf00ce50243a8875b06423ce41d081ad032a084c02c941f0e5201c40a69411013a105c0674071a83e3fbc0744059803625d4027875f06420e841088143012244b402c8f35030a15845008b890111016602c818300e1024600b8321003625d41088143009e1d7c3ab83a1035a061c0798aa901d5019e00d8975009e1d7c3ab8f39074206540338595118e00541ee907b00d305342d985cd086628043b985712822135a027c321003625d41d081951656013ca0f8a7f00d221440d48fef0aca2c1c0a7817f01da4c1c1e7809081db006c4ba8b2b009e29fc4288b07029e3cdc79c8066809f006c4ba8321074208440a1854b046a2c1c79a8433009d03ae00b89ad138e27944dd89dd0f7a078a074d06d0d0e215a067c2210ee61dbc38b81bb0c290276193842721b240cc2ba409187021c943c1878527b6339a034c14d00d2152a033c017135a267404889c680b30e840ca810d0202013c2bb8856809f0434080809c8037005c00d92fd12ed006e00d803b25ea00ec1a0803b0b2a4a7403380cf01d22b5c03380e903ee00ec25e8595003626c44d489af12fe16941d687bd0b160a541f687fb254e23ec48189a30666229c44b87f50c8e3fdc027927f134e136404f80590f56123c37681110ab210f4360818681d300ec2ca929d0076019c070cf37013e3e8c4d489af13560fb433b8903112e191c44189a6819f2694033c03b00364bd401d8595253a00ec94b803b0682019c01d85950036033c3bc80e90ce20abc0708111035a4c242978363276a00f4834933a81c300ec3db8067097a0382074c03b0f6e019c25e8fa301c302d417640cf80761edc03384bd003614d407080cd1f3203b456180eb019e03a407985ef01dd03a6074916281df03bc19a810b03c607e2077c22d1371033e34880cf11f63cf45848431137a2c4433b8eda81db044498480e9a76a03a2075c03b01c2019c25e80e3139503a68b1818720960592071c9bf13ce27844c78335074e1ccc3f540e180761edc03384bd0b2a)) (q (ReplayFast.packedGroup 6 0x8566e7819f1af1084e76c894502f2250a108c5ab0a8e2ebc2b085cc81ff04b407180c901c200fc0c18353003a03fc50c828f03de082e9268d7681ff007449a81c7051e07344d281ef07c9038e01d81830b22038c295852f0ad21de42e640e380761644096803f0192060c199803701ce010c4ba85690b9a1edc1a6835325961f544a681c903861d2437080e281a304b401d818302da034401b8043082d034601d816d030646bc01d85d1007e03240688779041503461a985d10f6e0ccc1a680d101fe254c399895c84173bdc78481eb1dbd010e2c88042836f089c06841358ac604d2096c3410075045615b8ed0819300ec0c0818322c600c400d8115025a25d40649147175d045601d818322c600c4027818100364ed4096897501122ebc22b8914807f00ec0c085b1231215441b1803f0b2a2bac1a08c5c807f060c0c0803b231200fc1058181007616c42a883c906de0d8c01a8031036e0934a298114836f0ab415384f319ce174208ac353006a060401d85b10aa20d8c018836f049a0d040db8d6c807f060c0c0803b24ee16c42a883c9074a0dbc1b190c906664aec156896d042200d4018824d068250dc34881151ada17bc6e18e29033e0b4c49b893d0f7a00fa108c03b030246240c1820b841640e2106c6910bde35ba08ac691022a03146b7420b8b6215441b69051287e4b72104c43908010816224896e84030fcc4b741f9888a25ba0fbc44312dd07ce220896e83e310fc4b741ef887a25ba0f5c43b12dd06fe210896e823706fc779400986860022060c4f70181026e08d809a8017014c00541e98dde2032075c60501d5079602084190836147c0f980050f6e078e405803a83bb014c005884111ba099431286610d41076e19d83391525076635789f283af18144f541d58d8e42320e9c2970075073ea3b8780820317bc08041cd928a071c4e241c99366071c49e41c39296071c4e541bf9c2614dc78c4199833e245a01cc1990071056e6a2817b1d750526072815b0ebe41f2088c5ab0291043e088810e8377174c84e41b98316246a0dbd211127506ce0ca8197035b03ec4ab81c5127d06a60c68699123506167e58a80826f061409b406980d2108a0c8c4dd12dd001e0038fb3240a124c7de409d83221b8c04e41919bf61b2c6fb40b99e8a154438d80b903d2192a05ccc390f2602e205bc46b016e25ba015c71f005505e61f8896e82ef006c4ba4173a7de4fd20a5c7b70c39051e15684c9055d0516291895a826f05a448d41358ad6173200bcd8d1bfa380c00b8dfe809f4bf402740fb8396074449940e78832138c20b40d19366271449f8b0113490216042808d00c6118a004c2b507760022061c59522c63cd463b805d038102f66e086d71b85015e02b891a816f518c0bc81911a8902763688e1e811f1644449925880fb49640924057824a1a6201cc59308e604d200fc09d11b5002e3129126800300ec00584d109de0bfc2db84d7003e003c000836306da004441a891b22fe00e492d8bad21d21dac04e93b7024a05da01ccdf10bb63192005c00b0076000442a81b90022246c0468168801700ec00088550372007c1df83630066010401c8df10a960b6c2b0927f0f6e015c00589b4803f007c01d85b709ae11ec477401f800206e418d850b05b500060008b79000216dc0e184d6800300ec41d8f99032e00ec000836b0b6e15448b384b509e6215405e8011106a01f404780b70b2a1bd42bd81470d2213fc00f40b78076215402bc01100ad023e0778397073204944198691017e17bc2eb8d6280fb023c01d80010b6e13cc42a80bd06ce004441a891b016e03bc1cb8399024a1a4464780c31fb600dc03e40c389e61a44092891b0186502c3ec85e90292088435a89b48187502c3ec85790292180c3b78136816f02dc008803b10aa023205bc03b0b6e15448b384f30186215405e883501a2089405b40d18022246c06887790eee1a6402089b4816f02dc7ed81731aad03467cc808f032e00ec000836b0b6e15448b384b509e6215405e88350022171c2bd854101a2105432e89b481a3246c068877d136a2b0c02081a903660ab40a240d18d321e1402081e9055a29d45db814a811f065c01d800106d616dc2a89167096a13cc42a8f99017a004441a891b0bba1054432857b01ce13fc3db87d901be007c04682ad136a052c3be8bb70d320e741d08124803f246c02b839f0dea2edc15580d101e63a8c0fb801f011d03468b1881f020207dc6df80fb011d02f6000836b0076065c0ab9167096a427a04ec72d008243c2000c03b22ce00ec05e84f309de48cc0a9800106fa0dd441a80110b6e065c068831b096a02740ab81ad029202344b781b700822dd44da41b792361a643ba89b51f661f8c03ec1b300fa343a0d6c19700760df425a8157106a034404e8153063600442db85c70af615043ec84ef106a06b4277808c835b0dd402b891b035a1a643bc877d136a3ecc17c81a90367139c6e884451bb906b60208125136a1ddc3be93b683531a643bc877d136a1054a3085eb1aa6353c6a88d551a9a1c7c33081ed0c4234020b9cb491df5055e2c8906a817b20ec01d4001800236e401d84ef000a15940a34001807620d42db91670aa22154068809d000202f441d803b02ae19a42db85510ac216442e3854503de0f9c7f18b751d3502f601d883522ce) (q (ReplayFast.packedGroup 6 0x35448d40e18076028409f805b0fb2038407b400192ea174425f84bb000103de4bc819d0a22059c09280f912e216340748677020626c43dc8de701be3e6484289910d3637a2070c03b014204fc4b8866912d220944b240a180761f6407b83510142038448d897104ba05e404680f19d7205ec69e40e181ee0d441cb805b05fa00ec3ec819d20f24bcc08280a104261cf439c811f24fe158409d91130972072464487871d36438407080f1106e058209dc03b04261f644b8817912f23b7477186c50d963b6c59b8ed8823f1a7401d40f781ee00ec3ec80d584ba04141aa803b04261f6409a8511033a25c40bc927f0ac2157c2b28a8101aa0e64979828106de1824308825501c24fbc0d340d5842606744b880bf0bde1a4406a8d7a820b0d5401d821322d641e43ec869d0c1903de48d811f0e660e344b880f710b624049ba8104823f07144a9405b80b62534248803a823318b401d4107838a246a02dc05b007616bc92f897280b7074c4ba813b0b4e2ae401d82990e860f040ce818f12e214040e2891b25e6084c1cc85ef0d2202fc083897f01fa016c22341078146361a082c21312f10406192803a81df05ac6b240d592ca028c49a40c1835a246a00cc59520a20062009c0130111006604681770032007401b8b04803302340338595253a16b42e6869102ee4bf45d080d5003217bc4c380c1131103560bb8ba100ce1a443ec85ef13862714060c1791d19019e97e8066816705c469c40ab8fa64772050c0a1007602ac05982f70baa06a2055c0a1007602ac059c2790fb2477a055d10301433ecc01d889d2429027e137803a810f021c01d409b97d60cc2043c11f01de026c01d804f0b2a021a04dc03b0182026c04f81190bbe0e7c6f880ef015602cc05087110f6206aa060c09b073e37c404f810701de04642ef80c101aa02ac15340c181de051a05cc1db049902cea29906905cd026e05580ef01363e64a29409b815600ec05080c10b2a246c07780b918ba026c0d280b31eb60abc3488100816700ec05c8595018216c448d80b30496041205cc0ab0076030448d80ef03820b9c55882a706ae09ca059c0b9015600ec05080c10b2a246c077806518ba026c0d2940d02a602cc8ac81e106ae0bf40f681751b9907b66958d3f1a420a9c157870b0dfe187c12c8d411a8607d481381ec83c334dc0ba8dc482a700ec0608153123502e6055803b0142030448d80ef013602e40a9c333020902862ca85b10141041601d80ab058a09ca059c09b007602ac8ac80b3020902e605c932506ae3e3c96c81e104e20b9a05cc71116ca0f1418e916703c209c415340b38b2a16c40598a09092a21cc07281530daa02e2082c0ab0136412c1f7803b018216542d882c90b9a3a6c3db84bb221a1f84862409b8076458c072810501360a72164c97302f225c2161c7ef155d0a7614e803a83c339f469481f91d05026e01d91631be20d8c04d85b10b2a078406080ab058a0b0c11a84bb1d350b160778713055d026e7e2851f01350b0e3be891b04e73a040bd8d2e820b456401d40c18182017c3a988e722c503062d891890aa201741b1923a815700ec79b80ab01620e842ca8f3504e60f34077896d12f61ef479c80ef009e246c1d08ab112d63cdc05580b10b2a3cd413983cd12f625c407982c312ea4ca48c48b3d20a225a4060897302f20412161c791271625a45bf8972858302ec9f7815c857f3b6c78981ef1de90ae615c897885773edc10c42b98cee207215bcd391d7207c475d42b39dbe3bdc0f88d5285571edc2e388ec855347c408982a59fb63c4a151ccc523e23362150cab50396294214bcd4f03ee3bd214ac00d086d0a467898ef503f2353a07ac5ab1f1e03d4175428f8efa01a2144cd4f050b3b6ca408f1284fb353c76d81f11de9044e1028eda821b043449b867b0225015602a8adf0cf225e213dcf1b23e23c3213bcee31e1a08146ab40fba64a03ea137c7d907f101d63af807484d70d1c39f940084d3164c5ac4155841e0f0c411815484cf124c29242639d423a240f78e9281ab035448583190e2109861e1820f267d097e2d58b4284b70b346ec424d83b22a9419b8a94848b12ec122424b8efa1732124cd9d1b4207bc6d442459f1e12e4142424381c64aba11ecd851aee07bc6be423b807a126c82a40978b5a423c04b9036847300ec3be880a846f00ec35f85ab21823f6a11ac4ef007508ce3b1803a846313cc01d422f8ba200ea116c5ab1f79068e1c58d6f045e362c0d183e1059a35d2115c1cb12b9089e3dc8a6a843f380475d85371d95087670d816f1aa9039e0738ef684274ae401d4085810a01a2105c4ef084e118a0e4c397069e4b5a0e3ce131c0e520468c41838732348a07fc54b08ae053a073c4291e51038e1aa803e81a300dc073403f80760604068803f01932344828403f8192038c01f893312ea034401d893f09de17443db834d06a645940e4893b1152070a071c03f20290346096803f0192060c0688063011200dc01880ff103a038c0e68179041503fe064893481a304b401f80c9007606040c180d101c2038c00e80ff04261df40e38945103a24cc49f81791c0e3b8c0da83d91b3a3a2490084bf0c5e2a4476e8ee10f42070a0e3c81d039a05e46e680fd043a071c1a989a4843b03f41a989528427084c10a8217903a05e40e6c1cd12b9) (ReplayFast.packedGroup 6 0x1dec01d41a396b200ea09ec13d0075022e045803a804b009401d419d85ce00ea0c9c72d0075064683c803a831f325c01d4183a5e600ea0bacdf1007505c67c4803a82df496c01d416ba5a600ea0b2d2590075058e965803a82b749fc01d4155a2c600ea0a9d09f0075052e7fb803a8293416401d41479eb600ea09dc5ab007504ce2d6803a8253164401d41278faa00ea090c5b10075046e275803a82171f3401d41098fb200ea082c5cd0075040e2e4803a81fb171c01d40f98b8a00ea072c5950075031e2c9803a814b3a24a408d2e80d705d46a7404d807615cc2b2856d06fe15dc0264017896243a200ac03b0b2a0e8479a803b00ce005c07e801506ae00ec1d0820f032a02942bb856d0ae616542e5804d8b9a414415540158076132400a8067009a41f41d0923b00d501be30086090f0901ae01d80670171013601d8067123600ec03380fd002e07f41ab806100d6013200ac03b0742165479a803b002e019c00a800d00de01ac09382ea802b00ec1fb8017002a142c07280c7040e1d7c01d85ab0a91031e01d85ab0c7a18fc2a740b9809a246a059c543008d02c6105803a805f3dd4058401780760e842ca8f35007603e42d580c7005e03f403384c90b2a065400b90a320e2049c05c87d51e72417c0598104817300ec12780f8802f00ec05c80c7002e00bc07e80670166040a07cc03b099200bc033815f01fa031c00b891b01f200ec033891b099200bc0f3897481f31a340598d14818f00ec03380fd005e0d5a05cc03b00ce246a00bc03b005e03f403380b3007600bc05c85ad01fa019c1d084c90b2a0d5c0469141247617e4277805d00c61edc84793a90032246c4ba821f03ce1b9c00b40b9807616b407e80670742083c264819506ae02349e49141247613bc02e8063099e4ea4268857712ea09d41c08729043d02ce05c81d88163152c094897506b607c408a402f80760e842ca802f1e69026e4b681cb129902160558970808f11a474d402f807602c401d92970076019c04d90710faa011c0ca820f07860e8415e84c9010a4f6c017851f1182181412f907d00ca4e4c145402f80761dc43bb87530a2203943ea820f078603f403384c904361cb44ba907d122201941458f39123607a405980f1005e38b40bd8d1e805f00bc8ae40b385660adc13e815b01e205ec16181bf0542355468f82010ce603e2042c03b0ea61edc1e180670742083c2648595032a02cc194878506f2149c29080850b8a1bd42bd84b3051502ce1e182bd06460524817838103fe01b45648004813700ec02380670b2a246c02690510119013634680b2808f00ec1e180670742083c2ca81951236013404d815507021fc418b8511062a23c44ba81330efa02140d781210276011c3bc877d05fa086c12c810b043a046c08480c68277083c1208b470505031e3be80c71bde05bc68f40c7805e17fc063883110723d347d881fb04123494a408e6e823734f40b78e068217011c17e8259011a098403182410c32039c08d811502c617f408541338076065403383a1013618dc0aa410b805e187c0fd88810411042630d86291cdd026e01d804d0786019c2ca85730ada026c294877924b1026e3c783790c4e2c2c838809b0662177411087730ebe042421b8e9a821317e401d404d80760f0c03383a10b2a0654026815520e20de42b683310ee61732026c03b1e720f0c10781090ada01343b99258809b06541d082bd0f1e042c1bc827905fa086c19887530efe1edc002840b0bd2185c5a88635187e01342fe822319f1042e32a81d6821300ec79c8195041e0f0c1d082bd02160424341860b22264fc41238f36821300ec10783a1032a0c5c28f913104f2165412a810902663fdc01d83a1041e16540ca85c501b215ec2598d16826700ec3bf91fb0ba1045e828803a821700ec2ca85dd20a21062083c03b0ada052c00240b181623cda082c97112f219dc76241038d1a34e207ec86f007503e62fe816523dd03de7ba800d232903a60998227021502ce0598d1881c305f49e240d58c162e42055c19112f1028e47280e30e1210cc879938081430a8c5a7400180761a4c000409f86961be43ec873f084a09ac25087890eba1eb43bd865c8003000404f80a113460e344dc821312f200ec3ec89710146246c33b8ae5104a07144ba898112aa074c1cc9263077e26fc2e8899307d2136414681168147000404f80a1134626e4109897900761f644b8916b06aa00ec33b8825159e260447d8399053e3cf40559333132626fc0c989548143027c109897900761f6409e80a1020a060c98985ef014603544d880fd13c103560ce80bf033e1ee46c540a3814200ec3ec8183020a1cbc4b886d312c9028604f8213033a0494273803b027a25e43ec897124ea0e6405f85ef0d22358c6f387b911d5027e04f803b027e084c4bc80010fb225c44aa8395020e00ec97d92ef137e0ef43d7899280b71f9c01d4001842600ec3ec86370142016c4f0800112ba25e401d87d912e2028c1cb835107ce0ef41ca87af1335028e05089ab071a00044ae805b13c225e401d87d912e216340ce87af0cee1ee40e2899b1812246c9318903120a45ac0828989017e4c4c42687f7051a028c0d140018142016c01d87d9033a25c45bb86f9027e2784074821312f21ee460488fb1e7a2c2400040a180761f64050813f01c2)))) (q (q (ReplayFast.packedGroup 6 0x1f9402440cf99be337409984b10236235c292804980d6377a003d1f11e0a001c5b28e710976046c25c8dab12363ecc78e81771c8e2e5441f884513de00844018fd50092086c05f8d86800f47c47828cdf19ba04ec00381290a0603b2003c13b19ba001c72380711b0e12ec08d80cf1b562a046ef8049102e3c7a0b6c6430509054e08d8416822304b45b4410f9e1a355c0fb8efa821b04a4063921881eb355c78d94811dc503ce54f8b2481d7043c0e2810c803f049c00f40e19d4234bc0fc8e9281532d2c00f87070e0202a2058c6c7200500a60148eba814b0294750409b89763edc862401f803e023400f809b169604240588f99166e0ab413180b992da25e414989668163042405c86908137007c06f841f065e0116007808c803f007c0d4924f008a2cdc034404581fa03e400f81090f6e0014022809b0d2206a492780b10173019c80b40b181be1a4448d80c10366069c15d86650626011a04dc01f0352037c92780fd008a1edc002819705762cdc0234045831602e200fc77d015203e406f801f008e12ec3db8005021203f43488045016206f4070901702ee026c48d40e1896203f407c87790666042408587b7000a10cc2fa8193162e03044bc8353069a24d480981b6816305fc15d81b312350116337813704320aec0cb819b032a000c0608143220a011200fc77d01521de43b980df271e1264927860b0a22007c09b868b2226086432f80b11de63c646ee8f171e2a3914311871f0bfa0382058c0b103f23be46e88ef7005638d2058cd511aa6355468f80b11a1d03861698734816318842f982d313a102a603480a328c1029e1b180a6814704a40a54055821e072c02a408192f219dc4b84077818e1052037c13302c901860c6819880630a4c4a840299d8607bc75c40278336095a00bc76d0eee0442007c16701c6009c0148031002e0764007806100de022410190f3002200d475e8dd503e2390a030c00f004e0184037c64301610186018801702a2009c03781db00ee08ba007c031002e0544013806f03b608bc00780611daa02c4093808480c300c400b8151004e01bc0ed822f00c2116403bc127010a3b4a030c13b0062005c117816d00c1003e09d8031002e009c117816d001e02c422c80618ee21512007c031002e0544013806f03b605b40ec80e30146003c04490f301ea4f9401a818700c2150c03b8f130102120c4b840819d7e39ac6c1820e80ef054403781db045e038c3bb8127010a3af472182f712d22b2c12d4061845e05b409d85450ee23bca018c02701c604ec02f941100c6020403082db2642028c2b0810500621d9477940318c86092475d8e0b01c206d45264017804e00a407180eb010600c401980171b92055403b90011ae101de6b9819f0375005e07180eb0066061c890803102aa020c0518035004e00a40b380f30a7e3e3c2a180170152054c03b81f103fe39bc107ca21060e3c62105c1090f0d07fe0cf8d8483e306ec809918c8377289c0bc812d144901de0aa815303760554772821500ee39820ddcb7b2319054e6f08dbd060e25aa054c1551ad236ec711819f1c9a01de1838a20802f04ec3188017025a08c4054865d03e607fc084836900ee2fb415740f38066374401880f3033e35f2079c0330062055449a40eb804e022423080b081c322ec7054029827604a40a9850317062e140f880e10111009e09d802702a62e0c8674027806e009c30980290375009e2298e3508a6038c75d8453006e059c0758dd102fa0b6c705816d08ba433c0388f5100c235f477b80271cc903ae22980eb1de600dc07180f31fea3ff44f7845d119a01bc7768ef50dae1932104c9b902f2046c4b8420796ea07cc5b840138c5e3a22007c00f002508066e88dcd03de37720e1c1ef1e35053e3e387b9163102ae28181f080df052c0a9806f040205b409d80ab00d205f42a38063016243ca013c027247d03560e18962815708bc3b8814f00de05f4093814b018e054c10090cd166d01be117806f0eee08bc0a9820701c6052c06380d50cde064409381d902a644840e6814b018e25c405880ab02f22b32037c06f040e038c0c3814b018e054c06a813b02da0cf411782f7041200d43c2854326dd082609d87710c0e1512037c2070296031c09d822f02da049c03787710a8a116459b406f82a6052c063822f024e50b410380e3030e03540378785221a027a037c22f024e081c07181870296031c0a980d508c6150c3c2806f2621081e0a580c702a6081ca30871d031a1df41174207831a0a3c117420180823ee20f9c60304421e0a0f5ce931d3207ac744409f813e3b4c76881f31db1027e04f8eed03de3c0a04fc1eb04063bca01dc09f0075048e091803a8033006401d406780ce00ea0ffc2ab007503d607a803a81a3034401d41fda52e00ea0fac21100750326064803a81ff03fc01d4043808600ea0f8d1af007507b6116803a812f025c01d41e984ba00ea0f3c89900750786134803a807300e401d41dba34600ea09ac13500750446088803a809f013c01d41d9922a00ea00fc01f007501f603e803a82af055c01d408f811e00ea061c0c30075053e0a7803a8393187401d41c18df200ea09fc13f007506ee0dd803a82db05b401d415182a200ea067c0cf007506fe561803a835f13d401d41ad84a600ea0d5ca910075069e37a803a834b) (ReplayFast.packedGroup 6 0x203c09c919e80e7355c08d8072810706fc03dc195093605d40aa839f04ce0502036c06d013501d607a8063803e0254003405f80f6336a01bccd9195e07e45a74029805201bc48d8153006e010436381688053020c0238201011a018c02380e300520f4c01381770026017c49f819f00e9020e0238035011901e6071808c80eb206c11e4063813e018c023826304620234156817700d73e6480b4063808e014e013808c807f48148c3806a80670ab41e5800a805b0f840824023a4a6094200dc40321e900661cb835107760ad43af81b100ea073c9af40178f720312007c0ad025a003c00c80170972190c05289791d4a190c365830101523aaa00ccd2f23e23a6200bc00f0c8600cc070400f801e13640ec80e3002e00d40568019024220a48908149002608bc0a889750afa031c3db8085010643547cc881509a6430c011897921c202f43c2872f126a25ac4bd81a10059006600784d903b20172007c00f046a3a62007c00f02363a62007c0e31d32003c01a80e8801f005c13184b90976003c00b8263065e185c5b290ab12ea004c0c0801b00323a2475185f11caa3a946cb88c31d520c040ee86610e8a1a7a00cce8b1d5e36647598e571d063ab4183805304ca07ec41f884111ba006200dc0ad01bd00662fb8661110e1d14350400f802e00d400780d1083e098a00bc035004e038c00d8975025a003c8908b69083e02ac00c81cd002e144a00dc111007e006c01a80271d1201e40968063042d01e601f853523063a240718e8103d600d401380ad105201e472a808f0a2605e43bb876d1d56068c40080c70239023e4148e89011e1ddc29787711d520c1c104408f804e3aac0c783d71389018e04787770a5d00fe2308e9909b200fc22f80a2807f00fc22c80831d1213640ec812d012e35b42428970807f02b40968084806b05f40094033846a02da00ec5250fc9004e096801300661d0c08580350f6e009c056801d12ea05dc4bc80d50b4a00fc15c894d01e624fa01fc971257a08fc486401d81920072019c01d006a009c07f8177202d007600e806301c643da00ec013003a1dc400e80ad00261df40c38033226604b45b4801f006a009c2a5832d12ea05dc10f8115042e0564114861902161ddc04080d501ce3c84167874913450076009812d003e04cc01f89752522007415f8095815a020201fc01b007d01760139016807f009c80b8035825a45fc090855106c600d4072806718b900d609089cf004e02b415680e3030e45fc04a855128ae029c5db833f0419004e01f82e5045e08d4117811b006a00fc0098f970266059400e805d2156038c3c3405d83fa009c056897901aa02643dc80fc802702b41178133004e00d44ba81fd23062da40b28979042e3b8c08a80b5002500fe01381fd202e068c8bf805d024215441b188292192009c05682ad007e00d44ba81fd018e0254117818721e6115c23080b3050e1e2490d8b6d067e044a059c027015a0ab410f80dd07a625b204cc2171da100d6007816f083e234a013c02702ee00d40f380c70113000449a40358322042401380ad12f205dc099812d03d205940a78971000225144a581790f720262013c0ad004e047c084835503e6479c013810902de1584056811f16ea38ea013c11f004e003c20f810902de158416d817d029a02cc07187890e42022440d803502960e640c1836d02c20bc4a0b414b804e04b405980e302121e242ea800f083e05bc2b082db029a206c11e8059067d02ce007841f027604a4281816b22aa28fc0be8b7c804f0d540c5818d025a009c08f820b0fca02ca013c18b029a052c09d81290a06009c514414b8aca01340a541598252045c09684fa82af08c411741278d2217bc6c3407380e6049a030c97100c225e20a7c2310101049e4b8823112f22cdc03040c3818600cc0ac92b722fd048e0638104823b053c4bc40ef9ac203bc6844113854e514c6b640ad846202b207ec1c31dc503a60c680371ff9025e82a8096815b049c11740a3825a028c00e4077807a01040aa406b824a40fc1cb917680c319dc003400d826203a2005c2af10860ab2003c00b001a001c0fb8f04800f001c00582971ddd0036003800b052e352a005c0070522001c13e91fb1b0e002c6ef8133001a1df40aa806b00c10036302816500ee0412005c11b03ad001e003800b07de0a22005cd4f015a002c318800d19ba1edc3be80051d8a0aec0bd81b8815b056c005c00d0462001c1f7800b01ca04a407e8f2312e225e40bc894500021f1c4e2400d9a9e001c1028f048017031c08d92c4800f3374003800d0016031c099811b08e608cc091803d1e261814318906103ca41ac10c8239023a0622005c007001600366798c9f0c0a0b1a005c007001a3b6c0568cdd01da3ecc25d84b916ca235c07b8049001502b666e84b102ae0a92006c0ad001a044c76b40ad801a001c66e80ad02da055c7ed82a91e1d02b600380ad02db03dc789400b9ca236c47968e7b1e5e37940058f4f04fd02b62b1800719ba3c4c7ed81d7015900360038cdd1a8235645ab860502da105420c8129001a3dd483584b1029505b63028b5719ba04cc08d8473046600f420d81ed03c60ff439b4007800e353a076ca81026612c47e540cf823612c488681570fca04da024c13309621492003c16d000e47c466e8cdf1e0a033c258811b02ae)) (q (ReplayFast.packedGroup 6 0x2a006c00d02ce0744007893a801b059c00681d1001e04644a5400f815a04a4096897112f219dc003c00705390036056833b12f204b44b883ed120e1fe43e383890cee059c1d681d107b60a4c097813302520594096800680070744056812d12e225e400183890f8e0fb447d89071e7a1fe40e589330017002c49e83a706720f6c149812e801702b44bc813d01f6252c4ba91cb025d000e00180ad026625e409689710cee0394288816707a2002c08281bf02f2007c76d4003826603942888167025a25c40a4804d022e05e40618083000603c2003c117003e030c0034005804e013c05681fd025a039408b8005006a090c0aa400980120ee41d589ca8013255c1d689628003000408f8002800304cc0848165023e04cc0288009021206b40138001015a003400d8125080600fc09f8fa9040e0c0c017400d80a2014c34c4001815a009c006808d0212003c07a8069008e04ac000400d826604240914009821200243af820b03e61e0c056811f00321974318808b0501002608481e3021200240ab8016801304cc006801300a204240d68027017e02ec3a3800911ce05cc03f40178212489400b4001826604240d6800112f1005e099800d0026014409e8109035a1a4400b80eb1b0d005e0a28975003a005c4bc400d82660eec09e8109035a009c446800d038204fc1f380ad00ae01f41cc84ab024e1a444bc84e70102005c6f34013804204240f18147046a069401580250026008c88980288027009c009402b8212078c013806502ba507c3a38021046a06943488013005304cc08481ad004e0b043638023083a12244b84021804e02c402880210d31008e1dd810903e61e24105860f0646011c034823518c1008609980270d8e04240d681d51fda084c01d400180021ee44a5401d82623872009d3c90535003e0018fdb15021e22005c0cd0181000e0108003001602dc051809e8017003c001802100f2011c0058231003a07f40bb80670122004c03b81f5000a01c41588142803b003c0058f9900b9003e005800f003a008c0ce80c0804700740078003004201e4005888d0212498c08d80470462246c01580eb05210076001802100f2011c00e810902e2126c01e804a803b000c010807900be011c011801d00f604ec07c8028804701e4005802d1f32008a016c02100061bdc02340238006008403c8047001e00ac00580150046246a015c231026619948d8402384620154148400f8006008403c800b0026003a00ec12100f5004e02f811b01ca00dc02382311f6604cc25a80d901a600740c28013002a035c62640138d2217bc148400f8236000c010807900260384023800f00160ef4084805f006e08c409984b5097e036c06c81850efe435c7bf81df0d220bd2009c003004201e4023800f06a2002c1de834b021208ec02f803704da0f7c14f81350702004c48d804b067e3e6402090a301dd003e007800a802702bc0d780390e4a1ca43bf400f81b60302006c10903c1002e08d8133001604240d68088801708c4010800300f20ab405c80e0800b007c2f780068007000c0158021000a0034118808d0016046c0d58225001d002e156800a801f023403a400d800a000c0468043005612ec118802102120d2c028888d01ea057c0958975001a071a002c00502120d2c0018043005612ec446815f002601441188b65004204cc08d84b90256235c0948975005a003412288c3013a2a3a002c0030056010c002878b021604f40f183570972235c7d9873f0ade401c02491ec800b010c0158003011a00140ca80870266046c25888d7008a147c2838911026d001625d82310266046c25888d70182065c0228507044a04a4002819700da45fa001c04301c60d340bb8027005608c4010811b000602ec21b85dd22ae003c03582ac800700ac25c811b0086038c1a9834d004e12ec1188b650042000c0078033044a01d2007c02704620914005c0b90149000e25c84b1023604cc01384bb04622d9489888d7001e01141b883690016008c2f78002808b04a4118857b0f160894002400f8236235c89884b9004e12ec1188b650a3a147c0078245055e002c0b08bf701be0a52007c027055a02e4713800f12d237041698eb0805704b40108079014201a402188d71f6604cc28881c900b6041c3b98779003e02147858f091c8600ac6ea89790a4a130483b4043883e0114021812d00c5010e030819100c212ec446802703c608c41a58351083e011401080590d7a14fc8519279008650b40a7800680b3018402c8351004e107c022815b0252049409b406180c2107c022813b0042078c48d806f00d2040c0e48971093e043454087e5000e1af45b0848701dd01be010823103c6107c02281d300de01cc00280130d7a33bc076407383a608c4112406f844a03d2030c1e3004204ec030806f02ca2a02037c0ad03a61af4112801280c300440fe841f008a074c07a8027015a25e43dc80d48043018407180ad004101863be8157011a00863be81e3166e0182009c02100260232025c06f082d0086010810f04ee012c13d8d56809708dc0f180f68043387403980f51aae3c6c010811b1e3607e477d8cef000a03b43bf40219aae07e477d8cef000a12ec31d811b019e36bc7d98b65086e12e47278e791e4e008430f826500950146013891a8097012c0fe89750176362404980cb00a2) (q (ReplayFast.packedGroup 2 0x145bd400383a2001c00181cb1265000e0568003071225e43e3812d12e20fb448387f9000e08ac056812907a225e40e5816316fe254c004833b10ce0f6c4a780150061001e0568979025a25c433b800302ce002c0e8894501ca001a005c1d1015a00345bf8979025a25c41f689070ff223ec79e87c70712) (ReplayFast.packedGroup 1 0x112da000c48d80050022001c056812d0006246c002897512f225c41f688fb1e7a1f1c41482ec800f0404002c0031236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33099 : (runProg 6 (evenMask 217) (s33099,get4 s33099 0) p33099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have good : Claims4 f s33099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4951 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z6350,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2549 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨Z1195,(R (R Z5317 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1930,(R (R Z6506 u44 44) u108 108),Z1930,Z1930⟩,⟨Z2763,(R (R Z7636 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨Z486,Z3876,Z486,Z486⟩,⟨Z1363,Z5591,Z1363,Z1363⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,Z7795,Z2877,Z2877⟩⟩,⟨⟨Z599,(R (R Z4801 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1499 93),Z6068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R (R Z5076 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1773,Z6388,Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z7492,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z3708,Z255,Z255⟩,⟨Z1231,(R (R Z5348 u20 20) u84 84),Z1231,Z1231⟩,⟨Z1968,Z6554,Z1968,Z1968⟩,⟨(R Z2813 u39 39),(R (R Z7667 u44 44) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z506,(R (R Z4738 u8 8) u72 72),Z506,Z506⟩,⟨Z1396,Z5743,Z1396,Z1396⟩,⟨Z2172,Z6808,Z2172,Z2172⟩,⟨(R u113 Z2921 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4825 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1534 93),Z6114,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨Z1824,Z6426,Z1824,Z1824⟩,⟨Z2626,Z7538,Z2626,Z2626⟩⟩,⟨⟨Z298,Z3767,Z298,Z298⟩,⟨(R Z1304 u81 81),(R (R Z5381 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2015 103),Z6596,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,Z7711,Z2840,Z2840⟩⟩,⟨⟨Z541,(R (R Z4758 u8 8) u72 72),Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z5988,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2231,Z6843,Z2231,Z2231⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z774 u80 80),(R (R Z4849 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1583 93),Z6154,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2455 16),Z7232,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,Z5226,Z1160,Z1160⟩,⟨Z1863,(R (R Z6466 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z7591,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2047,(R (R Z6638 u44 44) u108 108),Z2047,Z2047⟩,⟨Z2857,(R (R Z7752 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z562,(R (R Z4780 u8 8) u72 72),Z562,Z562⟩,⟨(R (R u29 Z1483 29) u61 61),Z6028,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),(R (R Z6910 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4888 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1650,Z6216,Z1650,Z1650⟩,⟨(R u113 Z2508 113),(R (R Z7276 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z988 u81 81),Z4981,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1751,Z6358,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z7357,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3641,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,(R (R Z5329 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1943,Z6518,Z1943,Z1943⟩,⟨Z2776,(R (R Z7645 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨Z1374,Z5608,Z1374,Z1374⟩,⟨(R u109 Z2121 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2881,(R (R Z7800 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4806 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6076 u44 44) u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7021 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5083 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u103 Z1797 103),Z6400,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),Z7507,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5358 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1973,Z6568,Z1973,Z1973⟩,⟨Z2818,(R (R Z7671 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨Z510,(R (R Z4742 u8 8) u72 72),Z510,Z510⟩,⟨Z1408,Z5785,Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z6818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4829 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z6126,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R (R Z7152 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z5193 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1831,Z6436,Z1831,Z1831⟩,⟨(R Z2651 u20 20),(R (R Z7548 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3774,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1311,(R (R Z5389 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z6606,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2844,(R (R Z7715 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z545,(R (R Z4764 u8 8) u72 72),Z545,Z545⟩,⟨Z1445,Z5996,Z1445,Z1445⟩,⟨(R Z2238 u108 108),(R (R Z6856 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3018⟩,⟨⟨(R u16 Z781 16),(R (R Z4855 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z6180,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u108 108),(R (R Z7241 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u62 Z3280 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z5254,Z1172,Z1172⟩,⟨(R Z1868 u108 108),Z6476,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5474,Z1347,Z1347⟩,⟨(R u103 Z2057 103),(R (R Z6644 u44 44) u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2863,Z7762,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1487 93),Z6038,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3051⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4905 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1656 u80 80),Z6238,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7289,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z6366,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7376,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨Z1205,(R (R Z5339 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1950,Z6536,Z1950,Z1950⟩,⟨(R Z2784 u126 126),Z7651,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z498,Z3884,Z498,Z498⟩,⟨Z1386,Z5653,Z1386,Z1386⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,⟨Z2885,Z7816,Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4813 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z6086,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z7086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u62 Z3169 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5093,Z1119,Z1119⟩,⟨(R u103 Z1808 103),Z6410,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3735,Z290,Z290⟩,⟨Z1254,(R (R Z5367 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u103 Z2004 103),(R (R Z6576 u44 44) u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2822,Z7675,Z2822,Z2822⟩⟩,⟨⟨Z519,(R (R Z4750 u8 8) u72 72),Z519,Z519⟩,⟨Z1412,Z5813,Z1412,Z1412⟩,⟨Z2187,Z6824,Z2187,Z2187⟩,⟨(R u62 Z2952 62),Z7847,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z722,(R (R Z4837 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1565 29),Z6136,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z7158,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,(R (R Z5204 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1847,Z6446,Z1847,Z1847⟩,⟨(R u124 Z2659 124),Z7552,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3799,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,(R (R Z5408 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u103 Z2026 103),Z6616,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2849,(R (R Z7734 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z550,(R (R Z4770 u8 8) u72 72),Z550,Z550⟩,⟨(R u124 Z1452 124),(R (R Z6004 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z4864 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7258 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3299⟩⟩,⟨⟨⟨Z139,Z3595,Z139,Z139⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨(R u45 Z1880 45),Z6484,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u62 Z2736 62),(R (R Z7613 u44 44) u108 108),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1354,Z5505,Z1354,Z1354⟩,⟨(R u103 Z2062 103),(R (R Z6652 u44 44) u108 108),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,Z7775,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),Z6052,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z934 u81 81),(R (R Z4940 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1723,Z6256,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z7323,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3427,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1091 u81 81),(R (R Z5057 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1761 u97 97),Z6378,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),(R (R Z7380 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5343 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1962,(R (R Z6544 u44 44) u108 108),Z1962,Z1962⟩,⟨Z2792,(R (R Z7660 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z502,(R (R Z4734 u8 8) u72 72),Z502,Z502⟩,⟨Z1391,Z5724,Z1391,Z1391⟩,⟨Z2161,(R (R Z6772 u44 44) u108 108),Z2161,Z2161⟩,⟨Z2889,(R (R Z7821 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4817 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z6096,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z7112,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3759,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z6586,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2830 103),(R (R Z7690 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z528,(R (R Z4754 u8 8) u72 72),Z528,Z528⟩,⟨Z1419,Z5974,Z1419,Z1419⟩,⟨(R Z2210 u44 44),(R (R Z6832 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z2976 124)⟩,⟨⟨Z767,(R (R Z4842 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1569 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7206,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u62 Z3266 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨Z1854,Z6458,Z1854,Z1854⟩,⟨(R u124 Z2668 124),Z7575,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3818,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1332,Z5434,Z1332,Z1332⟩,⟨Z2030,(R (R Z6630 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2853,(R (R Z7748 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z557,(R (R Z4774 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1469 29),Z6014,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4872 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z6202,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2495 49),Z7269,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3615,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1187,Z5309,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6494,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2749 62),(R (R Z7617 u44 44) u108 108),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨Z1358,Z5538,Z1358,Z1358⟩,⟨Z2070,Z6664,Z2070,Z2070⟩,⟨Z2873,(R (R Z7780 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z579,(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),Z579,Z579⟩,⟨(R u93 Z1495 93),Z6060,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6995,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4945 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1730,(R (R Z6268 u44 44) u108 108),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z7338,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z4953,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z6352,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),Z7347,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3633,Z182,Z182⟩,⟨Z1196,(R (R Z5318 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1936,(R (R Z6508 u44 44) u108 108),Z1936,Z1936⟩,⟨Z2764,Z7637,Z2764,Z2764⟩⟩,⟨⟨Z488,Z3877,Z488,Z488⟩,⟨Z1366,Z5594,Z1366,Z1366⟩,⟨(R u109 Z2110 109),Z6693,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,(R (R Z7797 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z605,(R (R Z4802 u8 8) u72 72),Z605,Z605⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7010,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R (R Z5077 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R Z1788 u33 33) u39 39),Z6392,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨Z1236,(R (R Z5351 u20 20) u84 84),Z1236,Z1236⟩,⟨Z1969,Z6556,Z1969,Z1969⟩,⟨Z2815,(R (R Z7668 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z507,(R (R Z4739 u8 8) u72 72),Z507,Z507⟩,⟨Z1402,Z5749,Z1402,Z1402⟩,⟨Z2179,Z6809,Z2179,Z2179⟩,⟨(R u113 Z2927 113),(R (R Z7826 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,(R (R Z4826 u8 8) u72 72),Z696,Z696⟩,⟨(R Z1552 u126 126),Z6116,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2386 45),Z7144,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3233 u61 61)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,Z5158,Z1134,Z1134⟩,⟨Z1825,Z6428,Z1825,Z1825⟩,⟨Z2628,(R (R Z7539 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u72 72),Z3769,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,(R (R Z5383 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6600,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,(R (R Z7712 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z542,(R (R Z4759 u8 8) u72 72),Z542,Z542⟩,⟨Z1440,Z5990,Z1440,Z1440⟩,⟨Z2235,Z6844,Z2235,Z2235⟩,Z2999⟩,⟨⟨Z776,(R (R Z4850 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1590 93),Z6156,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u44 44),Z7233,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,Z5231,Z1161,Z1161⟩,⟨(R Z1865 u108 108),(R (R Z6468 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2687 49),Z7596,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z429,Z3826,Z429,Z429⟩,⟨Z1342,Z5466,Z1342,Z1342⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6640 u44 44) u108 108),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2858,(R (R Z7753 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z563,(R (R Z4783 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1484 93),Z6030,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6912,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4894 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6218,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),(R (R Z7277 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3382,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1042,Z5003,Z1042,Z1042⟩,⟨Z1752,Z6360,Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3642,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1200,(R (R Z5330 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1946,Z6520,Z1946,Z1946⟩,⟨(R Z2781 u126 126),Z7646,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨Z1380,Z5610,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z6747,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,(R (R Z7801 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4808 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6078,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7030,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R (R Z5084 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u103 Z1798 103),Z6402,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),Z7513,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨(R Z1251 u72 72),(R (R Z5359 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1974,Z6570,Z1974,Z1974⟩,⟨(R u103 Z2819 103),(R (R Z7672 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z511,(R (R Z4744 u8 8) u72 72),Z511,Z511⟩,⟨Z1409,Z5798,Z1409,Z1409⟩,⟨(R Z2184 u108 108),Z6819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7831 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4831 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6130,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z5194 u20 20) u84 84),Z1141,Z1141⟩,⟨Z1834,Z6440,Z1834,Z1834⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7549 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3793,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,(R (R Z5399 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u103 Z2023 103),Z6608,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2845,(R (R Z7716 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z546,(R (R Z4767 u8 8) u72 72),Z546,Z546⟩,⟨(R u124 Z1446 124),Z5998,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2239 u108 108),Z6858,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3019⟩,⟨⟨(R u16 Z783 16),(R (R Z4858 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1594 93),Z6186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7243,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,Z5257,Z1175,Z1175⟩,⟨(R Z1869 u108 108),Z6478,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),Z7606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨(R u103 Z2058 103),(R (R Z6648 u44 44) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2864,Z7765,Z2864,Z2864⟩⟩,⟨⟨Z567,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),Z567,Z567⟩,⟨(R u93 Z1488 93),Z6046,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4908,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),Z6242,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,Z7291,Z2522,Z2522⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5028,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R (R Z5340 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1951,Z6538,Z1951,Z1951⟩,⟨(R Z2785 u126 126),(R (R Z7653 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨Z1388,Z5654,Z1388,Z1388⟩,⟨Z2156,Z6766,Z2156,Z2156⟩,⟨Z2886,(R (R Z7818 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4814 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6088,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2357 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 Z3173 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,Z5098,Z1120,Z1120⟩,⟨(R u103 Z1809 103),Z6412,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),Z7525,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3738,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2006 103),Z6578,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2823 103),Z7676,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z522,(R (R Z4751 u8 8) u72 72),Z522,Z522⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z6826,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z2965 62),Z7850,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z724,(R (R Z4838 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1566 29),Z6138,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7177,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z5208,Z1145,Z1145⟩,⟨Z1848,Z6452,Z1848,Z1848⟩,⟨Z2660,Z7560,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z342 103),Z3800,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,(R (R Z5411 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u103 Z2027 103),Z6620,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2850,(R (R Z7741 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z551,(R (R Z4771 u8 8) u72 72),Z551,Z551⟩,⟨(R u124 Z1455 124),Z6006,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u16 Z790 16),(R (R Z4867 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),Z6196,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7264,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3300⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z1181,Z5281,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6486,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2737,(R (R Z7614 u44 44) u108 108),Z2737,Z2737⟩⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨(R u103 Z2064 103),Z6656,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2869,(R (R Z7776 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z573,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),Z573,Z573⟩,⟨(R u93 Z1492 93),Z6054,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z4941 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1725,Z6258,Z1725,Z1725⟩,⟨(R u49 Z2526 49),(R (R Z7325 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3430,Z35,Z35⟩,⟨Z1095,(R (R Z5073 u20 20) u84 84),Z1095,Z1095⟩,⟨(R Z1762 u97 97),Z6380,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7381 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3689,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5345 u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1963,Z6546,Z1963,Z1963⟩,⟨Z2796,Z7661,Z2796,Z2796⟩⟩,⟨⟨Z503,(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84),Z503,Z503⟩,⟨Z1393,Z5734,Z1393,Z1393⟩,⟨(R Z2162 u44 44),Z6774,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2890,(R (R Z7822 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4819 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z6104,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z7113,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5114,Z1125,Z1125⟩,⟨Z1819,Z6420,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7535,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3762,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z6588,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),(R (R Z7698 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R (R Z4755 u8 8) u72 72),Z531,Z531⟩,⟨Z1425,Z5976,Z1425,Z1425⟩,⟨(R Z2211 u44 44),Z6834,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z4844 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z6146,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7208 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5218,Z1154,Z1154⟩,⟨Z1856,Z6460,Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R (R Z7581 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,Z5439,Z1335,Z1335⟩,⟨Z2041,(R (R Z6632 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2854,(R (R Z7749 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z559,(R (R Z4775 u8 8) u72 72),Z559,Z559⟩,⟨(R u29 Z1470 29),Z6016,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2308 45),Z6877,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z883,(R (R Z4875 u8 8) u72 72),Z883,Z883⟩,⟨Z1628,(R (R Z6206 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7271,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3310⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3617,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1190,(R (R Z5313 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6496,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z7618,Z2750,Z2750⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨Z1359,Z5541,Z1359,Z1359⟩,⟨Z2073,Z6666,Z2073,Z2073⟩,⟨Z2874,(R (R Z7781 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1496 93),Z6062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6996,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z962 u17 17),(R (R Z4946 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1733 u33 33),Z6270,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2530 49),Z7339,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z4955,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1749,Z6354,Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z7348,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3635,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1197,(R (R Z5320 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1937,Z6512,Z1937,Z1937⟩,⟨Z2772,Z7638,Z2772,Z2772⟩⟩,⟨⟨Z489,Z3878,Z489,Z489⟩,⟨Z1368,Z5597,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6696,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2879,(R (R Z7798 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4803 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z6072,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R (R Z7016 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5079 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z1789 u33 33),Z6396,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2588 49),Z7503,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3713,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1242,(R (R Z5352 u20 20) u84 84),Z1242,Z1242⟩,⟨Z1971,Z6560,Z1971,Z1971⟩,⟨(R u103 Z2816 103),(R (R Z7669 u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z508,(R (R Z4740 u8 8) u72 72),Z508,Z508⟩,⟨Z1406,Z5754,Z1406,Z1406⟩,⟨Z2180,(R (R Z6811 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z7827 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,(R (R Z4827 u8 8) u72 72),Z714,Z714⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3234 u61 61)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z1135,Z5161,Z1135,Z1135⟩,⟨Z1828,Z6432,Z1828,Z1828⟩,⟨(R Z2649 u60 60),(R (R Z7546 u44 44) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z3771,Z300,Z300⟩,⟨Z1309,(R (R Z5385 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u103 Z2019 103),(R (R Z6602 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2842,(R (R Z7713 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z543,(R (R Z4761 u8 8) u72 72),Z543,Z543⟩,⟨Z1442,Z5992,Z1442,Z1442⟩,⟨(R Z2236 u108 108),(R (R Z6849 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3011⟩,⟨⟨(R u16 Z778 16),(R (R Z4852 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1591 93),Z6172,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2469,Z7238,Z2469,Z2469⟩,(R u62 Z3278 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z5234,Z1167,Z1167⟩,⟨(R Z1866 u108 108),Z6470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5469,Z1343,Z1343⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6641 u44 44) u108 108),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2859,Z7757,Z2859,Z2859⟩⟩,⟨⟨Z564,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),Z564,Z564⟩,⟨(R u93 Z1485 93),Z6034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3042⟩,⟨⟨Z926,(R (R Z4897 u8 8) u72 72),Z926,Z926⟩,⟨Z1654,Z6224,Z1654,Z1654⟩,⟨(R u113 Z2512 113),Z7278,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z5008,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z6362,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z7369,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3644,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1201,(R (R Z5331 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1947,Z6524,Z1947,Z1947⟩,⟨(R Z2782 u126 126),Z7647,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1382,Z5621,Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z6753,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2883,(R (R Z7802 u44 44) u108 108),Z2883,Z2883⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4809 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z6080,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z7057,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R (R Z5087 u20 20) u84 84),Z1117,Z1117⟩,⟨Z1799,Z6404,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3722,Z282,Z282⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5363 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,⟨Z2820,Z7673,Z2820,Z2820⟩⟩,⟨⟨Z512,(R (R Z4745 u8 8) u72 72),Z512,Z512⟩,⟨Z1410,Z5801,Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z6821,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2942,Z7833,Z2942,Z2942⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4833 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),Z6132,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7154 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z5196 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1837,Z6442,Z1837,Z1837⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7550 u44 44) u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3794,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1321,(R (R Z5402 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2024 103),Z6612,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2846,(R (R Z7717 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z547,(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),Z547,Z547⟩,⟨(R u124 Z1449 124),Z6000,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2240 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u16 Z784 16),(R (R Z4859 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1595 93),Z6188,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7250 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,Z5262,Z1177,Z1177⟩,⟨(R Z1870 u108 108),Z6480,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z7611,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R u103 Z2059 103),(R (R Z6649 u44 44) u108 108),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2866,(R (R Z7769 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z568,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),Z568,Z568⟩,⟨(R u93 Z1489 93),Z6048,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6975 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z4911,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),Z6246,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),Z7311,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5046,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),(R (R Z6374 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2574,(R (R Z7378 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,(R (R Z5341 u20 20) u84 84),Z1216,Z1216⟩,⟨Z1954,Z6540,Z1954,Z1954⟩,⟨(R Z2786 u126 126),Z7657,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,⟨Z1389,Z5656,Z1389,Z1389⟩,⟨(R Z2157 u44 44),Z6768,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2887,(R (R Z7819 u44 44) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4815 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6090,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5103,Z1121,Z1121⟩,⟨(R u103 Z1810 103),Z6414,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2612 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨(R u93 Z1281 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2007 103),Z6580,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2827 103),Z7679,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),Z524,Z524⟩,⟨Z1414,Z5956,Z1414,Z1414⟩,⟨Z2189,Z6828,Z2189,Z2189⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z729 16),(R (R Z4839 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),Z6140,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z5210,Z1146,Z1146⟩,⟨Z1850,Z6454,Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R (R Z7571 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z343,Z3811,Z343,Z343⟩,⟨Z1329,(R (R Z5414 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u103 Z2028 103),Z6624,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2851,Z7742,Z2851,Z2851⟩⟩,⟨⟨Z555,(R (R Z4772 u8 8) u72 72),Z555,Z555⟩,⟨(R u124 Z1458 124),Z6008,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2303 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z793 16),(R (R Z4869 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1624,Z6198,Z1624,Z1624⟩,⟨(R u49 Z2490 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3613,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1183,Z5284,Z1183,Z1183⟩,⟨(R u109 Z1905 109),Z6488,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2742 62),(R (R Z7615 u44 44) u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,⟨Z1356,Z5525,Z1356,Z1356⟩,⟨Z2067,Z6658,Z2067,Z2067⟩,⟨Z2871,(R (R Z7777 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z6056,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6987,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z4942 u20 20) u84 84),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1727,Z6260,Z1727,Z1727⟩,⟨(R u49 Z2527 49),(R (R Z7336 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R (R Z5074 u20 20) u84 84),Z1096,Z1096⟩,⟨(R Z1763 u97 97),Z6384,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2578 49),(R (R Z7382 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3691,Z244,Z244⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5346 u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1966,Z6548,Z1966,Z1966⟩,⟨(R Z2808 u39 39),Z7662,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z504,(R (R Z4736 u8 8) u72 72),Z504,Z504⟩,⟨Z1394,Z5739,Z1394,Z1394⟩,⟨Z2170,Z6778,Z2170,Z2170⟩,⟨Z2892,(R (R Z7823 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z671,(R (R Z4821 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1531 93),Z6106,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u126 126),(R (R Z7130 u44 44) u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5117,Z1127,Z1127⟩,⟨Z1821,(R (R Z6422 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7536,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3763,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2012 103),Z6590,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2833 103),(R (R Z7705 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,(R (R Z4756 u8 8) u72 72),Z533,Z533⟩,⟨(R (R Z1437 u20 20) u60 60),Z5980,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2212 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z4845 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z6148,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u62 Z3268 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z5221,Z1155,Z1155⟩,⟨Z1857,Z6462,Z1857,Z1857⟩,⟨(R Z2677 u84 84),Z7587,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),Z3821,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1336,Z5455,Z1336,Z1336⟩,⟨Z2042,(R (R Z6634 u44 44) u108 108),Z2042,Z2042⟩,⟨Z2855,(R (R Z7750 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z560,(R (R Z4777 u8 8) u72 72),Z560,Z560⟩,⟨(R u29 Z1474 29),Z6020,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6880,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4884 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1641,(R (R Z6208 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u113 Z2506 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3619,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1192,(R (R Z5314 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1924,Z6498,Z1924,Z1924⟩,⟨(R u62 Z2754 62),Z7634,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1360,Z5571,Z1360,Z1360⟩,⟨(R Z2082 u72 72),Z6668,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2875,Z7790,Z2875,Z2875⟩⟩,⟨⟨Z593,(R (R Z4799 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1497 93),Z6064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (R Z7002 u44 44) u108 108),Z2329,Z2329⟩,(R u124 Z3096 124)⟩,⟨⟨Z979,(R (R Z4947 u20 20) u84 84),Z979,Z979⟩,⟨(R Z1734 u33 33),Z6272,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2531 49),Z7344,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z4959,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1750,Z6356,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3639,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1198,(R (R Z5328 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1940,Z6516,Z1940,Z1940⟩,⟨Z2773,Z7644,Z2773,Z2773⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨Z1369,Z5599,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6712,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,(R (R Z7799 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4804 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z5081 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u103 Z1796 103),Z6398,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R (R Z7505 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3716,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5353 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1972,Z6564,Z1972,Z1972⟩,⟨Z2817,(R (R Z7670 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z509,(R (R Z4741 u8 8) u72 72),Z509,Z509⟩,⟨Z1407,Z5757,Z1407,Z1407⟩,⟨Z2182,Z6817,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R (R Z7829 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,(R (R Z4828 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1554 29),Z6122,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z7151,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3235 u61 61)⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z1137,Z5179,Z1137,Z1137⟩,⟨Z1830,Z6434,Z1830,Z1830⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7547 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3773,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1310,(R (R Z5386 u20 20) u84 84),Z1310,Z1310⟩,⟨(R u103 Z2021 103),(R (R Z6604 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2843,(R (R Z7714 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z544,(R (R Z4763 u8 8) u72 72),Z544,Z544⟩,⟨(R u124 Z1443 124),Z5994,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2237 u108 108),Z6855,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3015⟩,⟨⟨(R u16 Z780 16),(R (R Z4854 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z6178,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,Z7240,Z2475,Z2475⟩,(R u62 Z3279 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,Z5247,Z1169,Z1169⟩,⟨Z1867,Z6472,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z7604,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5472,Z1345,Z1345⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6642 u44 44) u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2860,Z7760,Z2860,Z2860⟩⟩,⟨⟨Z565,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),Z565,Z565⟩,⟨(R u93 Z1486 93),Z6036,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6950,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3044⟩,⟨⟨Z927,(R (R Z4900 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1655 u80 80),Z6228,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z7286,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z5011,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1754,Z6364,Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3645,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1203,(R (R Z5336 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨Z2783,Z7649,Z2783,Z2783⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨Z1383,Z5624,Z1383,Z1383⟩,⟨(R Z2133 u97 97),(R (R Z6757 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2884,Z7803,Z2884,Z2884⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4812 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6084,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7082,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z5092,Z1118,Z1118⟩,⟨Z1800,Z6408,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3733,Z283,Z283⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5364 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1976,(R (R Z6574 u44 44) u108 108),Z1976,Z1976⟩,⟨(R u103 Z2821 103),Z7674,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z513,(R (R Z4747 u8 8) u72 72),Z513,Z513⟩,⟨Z1411,Z5806,Z1411,Z1411⟩,⟨(R Z2186 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,Z7834,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4834 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6134,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R (R Z7157 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,(R (R Z5203 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1845,Z6444,Z1845,Z1845⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7551 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z340,Z3795,Z340,Z340⟩,⟨Z1322,(R (R Z5404 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u103 Z2025 103),Z6614,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2847,Z7726,Z2847,Z2847⟩⟩,⟨⟨Z548,(R (R Z4769 u8 8) u72 72),Z548,Z548⟩,⟨Z1451,(R (R Z6002 u44 44) u108 108),Z1451,Z1451⟩,⟨Z2241,(R (R Z6864 u44 44) u108 108),Z2241,Z2241⟩,(R u124 Z3026 124)⟩,⟨⟨(R u16 Z787 16),(R (R Z4862 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1604,Z6192,Z1604,Z1604⟩,⟨(R Z2485 u80 80),Z7251,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1179,Z5264,Z1179,Z1179⟩,⟨(R u45 Z1879 45),Z6482,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R (R Z7612 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z3850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5490,Z1353,Z1353⟩,⟨(R u103 Z2061 103),(R (R Z6650 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,Z7771,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),Z6050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6977,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4939 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5053,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u97 97),(R (R Z6376 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,(R (R Z7379 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1223 u20 20),(R (R Z5342 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1961,(R (R Z6542 u44 44) u108 108),Z1961,Z1961⟩,⟨Z2787,Z7659,Z2787,Z2787⟩⟩,⟨⟨Z501,(R (R Z4733 u8 8) u72 72),Z501,Z501⟩,⟨Z1390,Z5718,Z1390,Z1390⟩,⟨(R Z2159 u44 44),Z6770,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2888,(R (R Z7820 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4816 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z6094,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5106,Z1122,Z1122⟩,⟨(R Z1815 u97 97),Z6416,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),Z7533,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3758,Z293,Z293⟩,⟨(R u93 Z1286 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2008 103),Z6584,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),Z7681,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z525,(R (R Z4753 u8 8) u72 72),Z525,Z525⟩,⟨Z1416,Z5958,Z1416,Z1416⟩,⟨Z2209,Z6829,Z2209,Z2209⟩,(R u124 Z2975 124)⟩,⟨⟨Z750,(R (R Z4840 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z7183,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5211,Z1147,Z1147⟩,⟨Z1851,Z6456,Z1851,Z1851⟩,⟨(R u124 Z2665 124),Z7572,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3813,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,Z5432,Z1330,Z1330⟩,⟨(R u103 Z2029 103),Z6628,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,Z7743,Z2852,Z2852⟩⟩,⟨⟨Z556,(R (R Z4773 u8 8) u72 72),Z556,Z556⟩,⟨(R Z1460 u84 84),Z6012,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2305 45),(R (R Z6868 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u16 Z796 16),(R (R Z4871 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1625 16),Z6200,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2491 49),Z7266,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3614,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,Z5302,Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z6490,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2748 62),(R (R Z7616 u44 44) u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨Z1357,Z5533,Z1357,Z1357⟩,⟨Z2068,Z6660,Z2068,Z2068⟩,⟨Z2872,(R (R Z7779 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),Z6058,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4943 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1729,Z6262,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z7337,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R (R Z5075 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z7384,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨Z1229,(R (R Z5347 u20 20) u84 84),Z1229,Z1229⟩,⟨Z1967,Z6552,Z1967,Z1967⟩,⟨(R Z2810 u39 39),Z7666,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z505,(R (R Z4737 u8 8) u72 72),Z505,Z505⟩,⟨Z1395,Z5742,Z1395,Z1395⟩,⟨Z2171,(R (R Z6799 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4822 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1532 93),Z6108,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z7132,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1132,Z5148,Z1132,Z1132⟩,⟨Z1822,(R (R Z6424 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z7537,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3765,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2013 103),Z6592,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2835,Z7706,Z2835,Z2835⟩⟩,⟨⟨Z539,(R (R Z4757 u8 8) u72 72),Z539,Z539⟩,⟨(R (R Z1438 u20 20) u60 60),Z5984,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2230,Z6842,Z2230,Z2230⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4848 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z6152,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R (R Z7231 u44 44) u108 108),Z2435,Z2435⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z5223,Z1158,Z1158⟩,⟨Z1860,Z6464,Z1860,Z1860⟩,⟨Z2681,(R (R Z7590 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1337,Z5460,Z1337,Z1337⟩,⟨Z2044,(R (R Z6636 u44 44) u108 108),Z2044,Z2044⟩,⟨Z2856,(R (R Z7751 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z561,(R (R Z4779 u8 8) u72 72),Z561,Z561⟩,⟨(R u29 Z1477 29),Z6024,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6882,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3035 124)⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z4885 u8 8) u72 72),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1643,Z6210,Z1643,Z1643⟩,⟨(R u113 Z2507 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3620,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1193,(R (R Z5316 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,⟨Z2757,Z7635,Z2757,Z2757⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨Z1362,Z5583,Z1362,Z1362⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,⟨Z2876,Z7793,Z2876,Z2876⟩⟩,⟨⟨Z594,(R (R Z4800 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1498 93),Z6066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z7008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z980,(R (R Z4948 u20 20) u84 84),Z980,Z980⟩,⟨(R Z1735 u33 33),Z6278,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),Z7345,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33099 ok33099)
