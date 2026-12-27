import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 9372081019704308629600) (lf 57349)) (node (lf 1035927981531652258) (lf 1116982328389730334) (lf 108861181181966) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 1117004865827602448) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 7527055302971760164908) (lf 1925315) (lf 1925315))) (node (node (lf 1122313) (lf 3522863) (lf 16845668388) (lf 1122313)) (node (lf 97318524510351) (lf 100066497396790) (lf 8560181045397803286550) (lf 97318524510351)) (node (lf 1679437) (lf 7527082315773431414812) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7896026214343152943150) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 3424615) (lf 1130538761970434152) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 116561319460942) (lf 8781541983078813581350) (lf 9002857884217955877012)) (node (lf 15034097864) (lf 7379472335485979164702) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187077582389300) (lf 9298167918430513791028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1286299) (lf 123151745310736) (lf 936845488912203788) (lf 1286299)) (node (lf 1564827) (lf 5234819088) (lf 8707800060372300988486) (lf 1564827)) (node (lf 1826971) (lf 9298122870339612098590) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 1144031961552699456) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1597575) (lf 3244301) (lf 738675560435449868) (lf 1597575)) (node (lf 3154485291) (lf 10939383848) (lf 7305649324896429572116) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 1117015860944044048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 9297978762848117375020) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3375425) (lf 101166882185272) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 112161125400640) (lf 7305658340891777351716) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 954848888547180572) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 8265060175009817395246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 3449251) (lf 792723703497785352) (lf 29139004465157)) (node (lf 101717107859607) (lf 1135023662652096579) (lf 1098979475960266808) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 810734798640676894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 9298059833138968330294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 819744752848519196) (lf 129751768203276) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 95661806960656) (lf 130857722298476) (lf 8389107765)) (node (lf 6241755165) (lf 95662746484776) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 9298122893429356281928) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 747682759824424974) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 918828892922937388) (lf 134150351650836) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 774704900767809564) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 9298059827641410191404) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3424585) (lf 1044936279022436408) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 136350381572160) (lf 108862657576996) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 9150503880653881835548) (lf 61028331806791) (lf 61028331806791)) (node (lf 139654017663206) (lf 9372080992216517935150) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136283269) (lf 3244417) (lf 101164197019656) (lf 117110136283269)) (node (lf 35737953558569) (lf 711654505045000208) (lf 15839133804) (lf 35737953558569)) (node (lf 12617996332616565440534) (lf 900806791725056030) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 113039213249465437307715638) (lf 9298167919530025418806) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1400995) (lf 1134996726765027356) (lf 7305586271203111387150) (lf 1400995)) (node (lf 4228309039) (lf 1116991671687872528) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 109955995140136) (lf 6376054863) (lf 6376054863)) (node (lf 140204310388927) (lf 9298122895628379537484) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 10403086356) (lf 2617368583)) (node (lf 130304812884133) (lf 1144021519413788718) (lf 8707610882799672016918) (lf 130304812884133)) (node (lf 128107132035209) (lf 8264916049926136627228) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258153) (lf 9298122878036193493036) (lf 7047258153) (lf 7047258153))) (node (node (lf 43433863553039) (lf 3424599) (lf 1130533262130511942) (lf 43433863553039)) (node (lf 99517816152213) (lf 1144024269602144328) (lf 1062946280223637542) (lf 99517816152213)) (node (lf 6510223439) (lf 9372080982320913285148) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 9298059832039456702516) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 10939269136) (lf 8781713103371979554824) (lf 12282159239)) (node (lf 516147) (lf 86865713807376) (lf 127555697705016) (lf 516147)) (node (lf 761939) (lf 7896125284738862252062) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 1117004865827602496) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682161262724) (lf 86865915412510) (lf 8707610878401625505806) (lf 1026919682161262724)) (node (lf 565315) (lf 116553870213136) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 1144026463994478632) (lf 15101305041) (lf 15101305041)) (node (lf 8523620417) (lf 1135030259721961550) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 286727) (lf 3416479) (lf 747682759421771784) (lf 286727)) (node (lf 31338833174565) (lf 1135014319085289502) (lf 127552879132686) (lf 31338833174565)) (node (lf 117111747289221) (lf 123151745400848) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 7379508371979579588652) (lf 1597603) (lf 1597603))) (node (node (lf 40134926016521) (lf 3359031) (lf 138000521805862) (lf 40134926016521)) (node (lf 131403519221927) (lf 100066497511478) (lf 114359276273686) (lf 131403519221927)) (node (lf 59928820162573) (lf 9371756723147742019612) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 900815587818078254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3342697) (lf 6051162634893771505672) (lf 1543675923)) (node (lf 65425170178103) (lf 123158389325902) (lf 8781587019075087368230) (lf 65425170178103)) (node (lf 14430150867) (lf 8264916051025648255006) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 900819985864589366) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 138549404860432) (lf 1071953477733564428) (lf 1286173)) (node (lf 2056371) (lf 783720896249823248) (lf 130855172161606) (lf 2056371)) (node (lf 2056395) (lf 9371954882630858309662) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 1135043453861691456) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1335443) (lf 3440913) (lf 1130504670935449612) (lf 1335443)) (node (lf 7181033515) (lf 123151745089571) (lf 91269397528596) (lf 7181033515)) (node (lf 127008023044231) (lf 1144050653250650128) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 94563235004460) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 108863463579718) (lf 7453250302387237781643)) (node (lf 11879694508) (lf 5235040320) (lf 828759099465728036) (lf 11879694508)) (node (lf 130306960662733) (lf 1134992876326354972) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 1008901980485697582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 8707601867903835865096) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 1135024764781297750) (lf 1062957276011003972) (lf 135802505322663)) (node (lf 134705007206597) (lf 9150395795362336374814) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618382004) (lf 8265060179407863906358) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12819095695) (lf 107212853215260) (lf 8781695091172493295628) (lf 12819095695)) (node (lf 12685058221) (lf 1008901980485435408) (lf 135255903092846) (lf 12685058221)) (node (lf 16980386013) (lf 819754091852234792) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 9298276015816687157320) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 828747553117241358) (lf 10000375941)) (node (lf 97318390292645) (lf 954857689941966892) (lf 6789140491931134230550) (lf 97318390292645)) (node (lf 57729796874249) (lf 900805692213231644) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8265060173910305767468) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3490125) (lf 1130538758749208632) (lf 774704907278172292)) (node (lf 29140480991253) (lf 138549404860480) (lf 127554355527716) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 1116978477548552220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017630382) (lf 900818886352961588) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 47830836371475) (lf 89620801110032) (lf 8707745983091911983112) (lf 47830836371475)) (node (lf 66524816023605) (lf 819740897712504848) (lf 1062977067220303976) (lf 66524816023605)) (node (lf 118211661586583) (lf 963857187447767070) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672231) (lf 918844280247222336) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29140078338053) (lf 1144000075715338268) (lf 8781325797102559870990) (lf 29140078338053)) (node (lf 8523341871) (lf 900819985864507408) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 117653516058664) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443547838) (lf 9371954907919625748556) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 96767426347030) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 107214463828020) (lf 891809493309505558) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 6641611578635998052380) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 9371954890327439704108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938911371) (lf 3391835) (lf 15570526312) (lf 96217938911371)) (node (lf 103916265447573) (lf 954875282128011340) (lf 101166210285606) (lf 103916265447573)) (node (lf 44535388905489) (lf 86865713889310) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 9150503893848021368884) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 109964249595920) (lf 6789068428839538032652) (lf 118209782145159)) (node (lf 417835) (lf 954849988058529808) (lf 135252279214136) (lf 417835)) (node (lf 1007711) (lf 954849988058923038) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 117653516173376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25841275035655) (lf 918823944785068062) (lf 891809492772634638) (lf 25841275035655)) (node (lf 1614019) (lf 138546787123216) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 139646433083432) (lf 942187) (lf 942187)) (node (lf 1024097) (lf 1144052852273938510) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 828747552714588168) (lf 1106053)) (node (lf 57728185999399) (lf 94568939094056) (lf 135249460641806) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 963886874261880848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 9150395803058917769260) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152083120300038) (lf 3211577) (lf 1130512369261789222) (lf 9740205152083120300038)) (node (lf 96218744414351) (lf 963877534855512118) (lf 129752439291926) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 7896026204447548293148) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 963865983540789294) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 3457393) (lf 76974940848136) (lf 14161191059)) (node (lf 30239992635415) (lf 138546787237955) (lf 134151559610406) (lf 30239992635415)) (node (lf 14430134419) (lf 7379481342685233922078) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 1008906378532094006) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663780156267462668) (lf 139646432993296) (lf 101164465455116) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 900814488306286608) (lf 129756331606096) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 783720896249823272) (lf 6510321749) (lf 6510321749)) (node (lf 136905708339384) (lf 9150503904843137646664) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 872488965) (lf 3195157) (lf 1044920335097200652) (lf 872488965)) (node (lf 11745452171) (lf 136350381572136) (lf 7674674278363839266836) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 711654507326717980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1116987273641459756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3260741) (lf 127555161251944) (lf 24740957921293)) (node (lf 1450156) (lf 116561319460928) (lf 1107982276363206692) (lf 1450156)) (node (lf 121509793800333) (lf 7896107269240841109532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 8265096203806836424750) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408787) (lf 3539325) (lf 91268592222216) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1135030264486920288) (lf 1062958375522631750) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 7379517371482252951582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1008906378532208694) (lf 2023543) (lf 2023543))) (node (node (lf 15100797085) (lf 85767142006812) (lf 792714907807285262) (lf 15100797085)) (node (lf 16980091053) (lf 819754091852234768) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1135006070465789992) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703804) (lf 1008918473160114252) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 10403037198) (lf 13221666949)) (node (lf 130303739125925) (lf 1135001675037114412) (lf 8560027923010472411158) (lf 130303739125925)) (node (lf 128106595147973) (lf 1134992876326158364) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1008900880974069804) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3440975) (lf 13154345028) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 139646432993344) (lf 135250937036836) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 9150548916650155622428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909417) (lf 963869282075672628) (lf 909417) (lf 909417))) (node (node (lf 10256632915856606773254) (lf 94568939094032) (lf 8707800026287440527368) (lf 10256632915856606773254)) (node (lf 11511308769138242388008) (lf 963856087935844368) (lf 7305793459875714990136) (lf 11511308769138242388008)) (node (lf 135804116066455) (lf 1144001175226941470) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 1008916274136809536) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414891845003001860) (lf 774708756708950046) (lf 90169483231246) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 963870381587218448) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 139646432968744) (lf 15101321375) (lf 15101321375)) (node (lf 1040509) (lf 963886874261880910) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 16845553686) (lf 13355786375)) (node (lf 1433647) (lf 107214463942708) (lf 1071953478404653078) (lf 1433647)) (node (lf 5302231115) (lf 7527055294175667142684) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093924) (lf 810743594733699118) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95667109314694) (lf 3318163) (lf 15973179502) (lf 95667109314694)) (node (lf 103915996881045) (lf 1117004870861127756) (lf 107763280150566) (lf 103915996881045)) (node (lf 6510223433) (lf 954849988058611742) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 1008905279020580916) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237129) (lf 5235040272) (lf 792723703766220812) (lf 1237129)) (node (lf 94905178124558540946620442) (lf 1134993975837704208) (lf 127556503011396) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1134993975838097438) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 139646433083456) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 86866653634590) (lf 1062946278613024782) (lf 56628540203047)) (node (lf 1613893) (lf 954873077803057168) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1117015860944044072) (lf 1990885) (lf 1990885)) (node (lf 991297) (lf 9371954912317672259668) (lf 991297) (lf 991297))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1130531058946473992) (lf 1597573)) (node (lf 57727112224777) (lf 107214597963816) (lf 6124994653782087483412) (lf 57727112224777)) (node (lf 56630687899719) (lf 1008923970718318608) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 819749695416352812) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3473723) (lf 1130531060959739942) (lf 109960357789828)) (node (lf 131404458745999) (lf 109955995140131) (lf 8707908120375079010326) (lf 131404458745999)) (node (lf 130306155323595) (lf 9371765730346996776988) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 1144009971319963694) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 792711608869699592) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 139651063988302) (lf 12349472824) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 8264925058224903012382) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 7527172402059630149686) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414155484147122316) (lf 878288799225069596) (lf 114358605185036) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 1116987273641295888) (lf 129757942218856) (lf 4362575901)) (node (lf 6241820749) (lf 1144008871808172072) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 1008916274136858696) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1130534357749841932) (lf 1409392645)) (node (lf 1417261) (lf 139651063988264) (lf 114359142055956) (lf 1417261)) (node (lf 57729259987013) (lf 7895918118056491204636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 900814488709169196) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 891813891691561016) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 123151745286179) (lf 9002839860469435924516) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9371846795140289593372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 9150593962542034059310) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925125) (lf 3441023) (lf 936845488643768328) (lf 12147925125)) (node (lf 1515577) (lf 1144050655733727352) (lf 1062963873080770640) (lf 1515577)) (node (lf 1098999269653250196) (lf 8264961087021922041886) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260727) (lf 8265096208204882935862) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 1008913529384468508) (lf 6124994650483552600078) (lf 303139)) (node (lf 4362592311) (lf 98961281417232) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1008906378532012072) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8265096220299510841420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1098963530759962638) (lf 1543577607)) (node (lf 130304007577765) (lf 107214061174830) (lf 7305658333195195957270) (lf 130304007577765)) (node (lf 128106595147913) (lf 6715389547731715719196) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8265096202707324796972) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270731) (lf 3391829) (lf 1130534361507938372) (lf 43431850270731)) (node (lf 93091568025196665124454420) (lf 109964249645128) (lf 891809494383247398) (lf 93091568025196665124454420)) (node (lf 44535523155985) (lf 9298167905236374257692) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315726417) (lf 1144013269854847028) (lf 7315726417) (lf 7315726417))) (node (node (lf 14429642899) (lf 98966985670672) (lf 134149546344456) (lf 14429642899)) (node (lf 16711622837) (lf 1144000075715018768) (lf 114361557975096) (lf 16711622837)) (node (lf 1108003719927611542) (lf 9150485867354883948574) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 112155421147200) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692565637) (lf 810734798842003486) (lf 7305658328797149446158) (lf 125905692565637)) (node (lf 1144019320927797406) (lf 1144014369366392848) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621446814) (lf 1144024264971190312) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8523817057) (lf 1117010363385823310) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 828752501791981604) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 1008913530995081268) (lf 107762206408726) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 9297942725255005323292) (lf 15772262603) (lf 15772262603)) (node (lf 136355080077512) (lf 819750793988456494) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 9346855575561) (lf 3514795) (lf 16846340214) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 1135019269370642508) (lf 7674737338654227218470) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1134993975837786142) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867093) (lf 8265096207105371308084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515657) (lf 117658683621392) (lf 792724803277864972) (lf 1515657)) (node (lf 1548443) (lf 98959536488464) (lf 135253084520516) (lf 1548443)) (node (lf 1810587) (lf 9150539910550412492830) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 1144030862041055296) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100617059360903) (lf 963857187447791646) (lf 101164599672846) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 1144024264971190288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1144050653250650152) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9372062999808240975958) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 9372081032898448162936) (lf 155653)) (node (lf 1035923583015338118) (lf 1116979577060089886) (lf 114358739402766) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 1135019264605519888) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 8264925065921484406828) (lf 1925283) (lf 1925283))) (node (node (lf 22541129293831) (lf 3391797) (lf 1044925283906158628) (lf 22541129293831)) (node (lf 131403519221931) (lf 100060054945846) (lf 8707754997987748134934) (lf 131403519221931)) (node (lf 42336231399437) (lf 7896017197248293535772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8264961095818015064110) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851340) (lf 3178857) (lf 1130534364192292972) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 117653516173379) (lf 114360350015526) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 7527046288075924013086) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582258228) (lf 9371954894725486215220) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1302683) (lf 123158389325840) (lf 11812306956) (lf 1302683)) (node (lf 2056383) (lf 136347495235600) (lf 9076734941847163109446) (lf 2056383)) (node (lf 1728715) (lf 9371909846634584522782) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 1117015860944044096) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1204363) (lf 3293453) (lf 1130494775330652172) (lf 1204363)) (node (lf 3020251147) (lf 5235040296) (lf 90169885884436) (lf 3020251147)) (node (lf 127008023060679) (lf 1135030259721961488) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 9371765739143089799212) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3408193) (lf 101166881923128) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 112155286855744) (lf 91270471270436) (lf 8781505959783715618958)) (node (lf 121510062301381) (lf 963856087936139292) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 9150503890549486485550) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 3187075) (lf 6789140484234552836104) (lf 46732801187861)) (node (lf 135802102669479) (lf 1144030864524427348) (lf 1107986675215024184) (lf 135802102669479)) (node (lf 134704470319301) (lf 7379508364282998194206) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 9371846809433940754486) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 878301993364799516) (lf 134149814779916) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 918829986595848208) (lf 134156257230956) (lf 4094009373)) (node (lf 8389369885) (lf 1008901980485435432) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 9150593976835685220424) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 1130494775464869902) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 918841537910636588) (lf 135249863294996) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 783712100156768284) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 9371846803936382615596) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3375437) (lf 1130531062167699512) (lf 112710479093893)) (node (lf 1482805) (lf 136347495456832) (lf 8781541981979301953572) (lf 1482805)) (node (lf 44535523106831) (lf 9298077833243826683932) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983726) (lf 7379517383576880857140) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 89620666875920) (lf 8560117987306438590472) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 85764591550480) (lf 15973351534) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 918821190502973470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672243) (lf 9371954895824997842998) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1466531) (lf 1134992876326379548) (lf 7674521152677973508110) (lf 1466531)) (node (lf 4228309023) (lf 1135006070465789968) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 112155286831144) (lf 8523604055) (lf 8523604055)) (node (lf 140204310257855) (lf 9371909871923351961676) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 16845537300) (lf 4764852231)) (node (lf 130303739076749) (lf 819754099167117364) (lf 8781397859094644441110) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 9150359765465805717532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032777) (lf 9371909854331165917228) (lf 8121032777) (lf 8121032777))) (node (node (lf 25840603750411) (lf 3473751) (lf 1107994370387132486) (lf 25840603750411)) (node (lf 134702322573477) (lf 112161125417036) (lf 1098975077242667046) (lf 134702322573477)) (node (lf 53331750412305) (lf 783713199668396062) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 9371846808334429126708) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 4496818192) (lf 792711609138135052) (lf 14429642887)) (node (lf 516139) (lf 900806791724777488) (lf 129754720993336) (lf 516139)) (node (lf 761931) (lf 9150503881753393463326) (lf 761931) (lf 761931)) (node (lf 9372063017957968363734) (lf 1135019264605519936) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526040113556504708) (lf 107212987432990) (lf 8781397854696597929998) (lf 8412526040113556504708)) (node (lf 581699) (lf 117653516058640) (lf 581699) (lf 581699)) (node (lf 123709958095056) (lf 123151745400872) (lf 123709958095056) (lf 123709958095056)) (node (lf 1024121) (lf 1144037459110920270) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 1130494775062216712) (lf 548871)) (node (lf 22542605918217) (lf 1144003926154002462) (lf 129751902421006) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 136347495546896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7527082324569524437036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061023700435124228) (lf 3408183) (lf 828753601303609382) (lf 9740061023700435124228)) (node (lf 105015240155279) (lf 100060793167926) (lf 8560226081394077073430) (lf 105015240155279)) (node (lf 59928551661581) (lf 819740898383806492) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 918829986595995694) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 3244397) (lf 6124949611188743929864) (lf 3422740499)) (node (lf 31339772698647) (lf 136350381572174) (lf 127554489745446) (lf 31339772698647)) (node (lf 16309199059) (lf 9150359766565317345310) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 918834384642506806) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478020865789331144716) (lf 138546787147792) (lf 1098975075497836556) (lf 10478020865789331144716)) (node (lf 1400987) (lf 810742494416699408) (lf 134153707094086) (lf 1400987)) (node (lf 1663131) (lf 9298275992726942973982) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933496) (lf 1144050653250650176) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597587) (lf 3457297) (lf 936825696562053132) (lf 1597587)) (node (lf 11745468587) (lf 123156241842216) (lf 828759098391986196) (lf 11745468587)) (node (lf 1035945575462789314) (lf 1144052852273938448) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 954857684640202796) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3178821) (lf 138001998282822) (lf 1155085)) (node (lf 11879694508) (lf 13086867520) (lf 891809494249029668) (lf 11879694508)) (node (lf 121510062301325) (lf 1144000075715313692) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 1116988373153202222) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 792724803009429512) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 1117015860944044099) (lf 936857585956028486) (lf 135801968320663)) (node (lf 121510330671253) (lf 9297969747952281223198) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150688575524852891828) (lf 9150503894947532996662) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14966579343) (lf 918823944650850332) (lf 8781713105571002810380) (lf 14966579343)) (node (lf 12685058205) (lf 1116988373152940048) (lf 135256305746036) (lf 12685058205)) (node (lf 15101304989) (lf 98960341893160) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 9372062992111659581512) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 882790748645785614) (lf 11074117765)) (node (lf 97318390292621) (lf 1008900880973979692) (lf 7231862349700968775702) (lf 97318390292621)) (node (lf 12101532530700077023300) (lf 918820090991149084) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257863) (lf 9150503889449974857772) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3539277) (lf 1130517868833275972) (lf 918820095354028164)) (node (lf 31339638464533) (lf 138546787147840) (lf 129753378816036) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 1144000075715428380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976937) (lf 918833285130879028) (lf 7449976937) (lf 7449976937))) (node (node (lf 47832446984211) (lf 86865915133968) (lf 108860778528776) (lf 47832446984211)) (node (lf 66524279119913) (lf 85766202163216) (lf 1071984266475061352) (lf 66524279119913)) (node (lf 135804116164759) (lf 1008893184392560670) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672215) (lf 109956397858880) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 55528894341157) (lf 1144021518205829148) (lf 9076473702282449567758) (lf 55528894341157)) (node (lf 8523341855) (lf 918834384642424848) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 123151745286184) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 9298276018015710412876) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 138000521674774) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 918833290969448500) (lf 936845489583292438) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 6715398554930970476572) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 9372062976718496792620) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911367) (lf 3440987) (lf 16846225512) (lf 96217938911367)) (node (lf 101716973625493) (lf 1008918473160097859) (lf 8560118003799113007142) (lf 101716973625493)) (node (lf 6510223437) (lf 900806791724859422) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 9298077846437966217268) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 112155286855696) (lf 81373255860236) (lf 7896026205551422750854)) (node (lf 417819) (lf 963857187447488528) (lf 108864805060676) (lf 417819)) (node (lf 680011) (lf 963857187447881758) (lf 680011) (lf 680011)) (node (lf 9372063017957162926262) (lf 123151745400896) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 56628003282983) (lf 918821190502998046) (lf 936845489046421518) (lf 56628003282983)) (node (lf 1630403) (lf 139646432968720) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1008922871206674472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024065) (lf 9298122900026426048596) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 10402988040) (lf 1138821)) (node (lf 57727112241161) (lf 95668450738216) (lf 8707908115977032499214) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1117009263874179088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 9371756731943835041836) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083120300036) (lf 3227961) (lf 11141341222) (lf 9740205152083120300036)) (node (lf 131403384971431) (lf 1008913531129298998) (lf 130851950936086) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 8264961085922410414108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1008901980485582894) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 3482023) (lf 8559919828922833928200) (lf 12013723795)) (node (lf 65424633159703) (lf 138551552344142) (lf 135251071254566) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 783713201815928862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1116992771199598646) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312397) (lf 139651063988240) (lf 9002839847275296391180) (lf 10537312397)) (node (lf 1548349) (lf 94563234840592) (lf 130855843250256) (lf 1548349)) (node (lf 6510321741) (lf 94562295316520) (lf 6510321741) (lf 6510321741)) (node (lf 136905574121656) (lf 9298077857433082495048) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1130531059214909452) (lf 1409359877)) (node (lf 15772016811) (lf 138549404860456) (lf 101165002326036) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7379409283991684235292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1135001672419377196) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3293509) (lf 138004279984232) (lf 42333143965709)) (node (lf 1466419) (lf 117658683621440) (lf 101166076067876) (lf 1466419)) (node (lf 130305886822541) (lf 8265042150715703230492) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 9150548926545760272430) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 3359103) (lf 8560036922513145774088) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1144037459110920259) (lf 1071965574777389126) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 819741998834958366) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511255) (lf 1116992771199713334) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843359) (lf 107212853329948) (lf 6789068429939049660430) (lf 1843359)) (node (lf 16980091037) (lf 98960341893136) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 100059853537320) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054572732) (lf 1117004865827618892) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 1130531059349127182) (lf 13221798021)) (node (lf 130303739125901) (lf 1135001672419401772) (lf 9076536757075279380502) (lf 130303739125901)) (node (lf 110514274869385) (lf 1144000075715117084) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1116987273641574444) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3457359) (lf 16845930564) (lf 918828892453707908)) (node (lf 93089501971846011145191444) (lf 139651063988288) (lf 8707908128071660404772) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9298122869240100470812) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 1008905279020466228) (lf 7449944145) (lf 7449944145))) (node (node (lf 10256777044238822162438) (lf 94562496643088) (lf 127552476479496) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 1008892084880637968) (lf 7674728341350577111096) (lf 12416639157)) (node (lf 1108007568553951430) (lf 7527172388865490616350) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 1117002666804314176) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414894044026257412) (lf 774706001822973982) (lf 8560027918612425900046) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 1008906378532012048) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 109956397858856) (lf 17114587351) (lf 17114587351)) (node (lf 8523849825) (lf 1117009263874179150) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 747687708499165220) (lf 10134610055)) (node (lf 25841409253391) (lf 954862087988478004) (lf 1107982275423682582) (lf 25841409253391)) (node (lf 5167996939) (lf 7895990175650529263644) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 7379508373079091216430) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95668115988618) (lf 3375457) (lf 16846274670) (lf 95668115988618)) (node (lf 134702859460773) (lf 1135019264605519907) (lf 8560172046994641551398) (lf 134702859460773)) (node (lf 5436416017) (lf 963857187447570462) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1116991671688085556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515671) (lf 13086867472) (lf 7305649320498383061004) (lf 1515671)) (node (lf 1564861) (lf 1144001175226662928) (lf 129755526299716) (lf 1564861)) (node (lf 1810643) (lf 1144001175227056158) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 1008922871206674496) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811084653856798556166) (lf 954852741804097566) (lf 1071953477867782158) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1008916274136809488) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1135030259721961512) (lf 1876163) (lf 1876163)) (node (lf 794689) (lf 9372081013107238862932) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1130533257969762312) (lf 1138823)) (node (lf 57728185999369) (lf 10939269160) (lf 792716007721582612) (lf 57728185999369)) (node (lf 47833655336967) (lf 1117010363385823248) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 7896026213243641315372) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3506491) (lf 1130533259983028262) (lf 1138699)) (node (lf 7010555477762724118670) (lf 109962102112320) (lf 792724804888477732) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 900805692213428252) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 7822320302841473335342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3252619) (lf 78074452492296) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 1008922871206674499) (lf 1044936280431722552) (lf 93696104703966975552176150)) (node (lf 12544308438262509879364) (lf 9150368773764572102686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641074869) (lf 900819986267308086) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 89620666974236) (lf 8560226075896518934540) (lf 1302559)) (node (lf 8389140541) (lf 1135001672419213328) (lf 130857453863016) (lf 8389140541)) (node (lf 8389369941) (lf 819750793317302312) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 1117002666804363336) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 1107970729880502284) (lf 4630618117)) (node (lf 24741897609229) (lf 810742501865848876) (lf 127553281785876) (lf 24741897609229)) (node (lf 40136939708425) (lf 9150296715071022415900) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 7896107278036934131756) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017453136196747268) (lf 3260743) (lf 936849885817864248) (lf 81000834017453136196747268)) (node (lf 16308936883) (lf 123156241842240) (lf 7305793448880598712356) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 918820091125661724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 9298167915131978907694) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408773) (lf 3473791) (lf 11812274184) (lf 14295408773)) (node (lf 35737953558581) (lf 1144052854756982908) (lf 1071971072335528016) (lf 35737953558581)) (node (lf 1761367) (lf 9150404802561591132190) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 9298113876334496874550) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 319523) (lf 1116982328255512604) (lf 792716007318929422) (lf 319523)) (node (lf 4362592303) (lf 954862082686615568) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1116992771199516712) (lf 6510338135) (lf 6510338135)) (node (lf 8523800687) (lf 9298113888429124780108) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1107970730014720014) (lf 2617319431)) (node (lf 103915728511117) (lf 95662746656814) (lf 7674593214670058078230) (lf 103915728511117)) (node (lf 128107132035269) (lf 774704902110019612) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9150539918246993887276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204103) (lf 3424597) (lf 13288824902) (lf 17043571204103)) (node (lf 101716973740197) (lf 1117002666804314179) (lf 936845490657034278) (lf 101716973740197)) (node (lf 53331750412361) (lf 9371954881531346681884) (lf 53331750412361) (lf 53331750412361)) (node (lf 893009) (lf 7527172400960118521908) (lf 893009) (lf 893009))) (node (node (lf 10671546503) (lf 100059182293008) (lf 135249057988616) (lf 10671546503)) (node (lf 136351858475188) (lf 86864103194640) (lf 8560226100085774745656) (lf 136351858475188)) (node (lf 1108007568553853078) (lf 9298059819944828796958) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323415) (lf 954875276826345536) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 810742502000967812) (lf 819744752982736926) (lf 7674593210272011567118) (lf 810742502000967812)) (node (lf 4362592313) (lf 109955995140112) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 1008918473160097832) (lf 1843297) (lf 1843297)) (node (lf 8523817025) (lf 1135024762163740750) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 891802896575283236) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1135006073083625524) (lf 8560172038198548529174) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 9371729701549977747484) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 7379517380278345973806) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3162467) (lf 1130533264412213352) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 1144026466477916236) (lf 108862791794726) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1144001175226744862) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528305913909) (lf 9298113875234985246772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101165137297544) (lf 117653516083216) (lf 7674593209172499939340) (lf 101165137297544)) (node (lf 2056381) (lf 100059182333968) (lf 8707908145663846449220) (lf 2056381)) (node (lf 1827027) (lf 9298113863140357341214) (lf 1827027) (lf 1827027)) (node (lf 8121131065) (lf 1008923970718318656) (lf 8121131065) (lf 8121131065))) (node (node (lf 127005875364007) (lf 963877533244899358) (lf 7305793436785970806798) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 112155421147152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1144052852273938472) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9372081014206750490710) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 738675560167014408) (lf 90119)) (node (lf 1035927981061849222) (lf 1134996726899245086) (lf 8781587005880947834894) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 1144026463994478608) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 6715425585324827770924) (lf 1990851) (lf 1990851))) (node (node (lf 40133315338247) (lf 3424565) (lf 1071946881670430756) (lf 40133315338247)) (node (lf 105015240155303) (lf 107214598045750) (lf 8781541974282720559126) (lf 105015240155303)) (node (lf 59928820162629) (lf 8264952078723155656732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 9150404811357684154414) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851336) (lf 3211625) (lf 1130537662727225452) (lf 1225023080250851336)) (node (lf 1499191) (lf 117660831105102) (lf 8560226090190170095654) (lf 1499191)) (node (lf 1728595) (lf 7822194193255813709854) (lf 1728595) (lf 1728595)) (node (lf 112434676557187076642734132) (lf 9298276004821570879540) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269907) (lf 136350381572112) (lf 1044931879969292300) (lf 1269907)) (node (lf 1466539) (lf 138546786926608) (lf 127556637229126) (lf 1466539)) (node (lf 2056403) (lf 9150593953745941037086) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 1135030259721961536) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335435) (lf 3375377) (lf 96766419492876) (lf 1335435)) (node (lf 7181017131) (lf 13086867496) (lf 8707601874500905631764) (lf 7181017131)) (node (lf 118210990497927) (lf 1144037459110920208) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 900814488306450476) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3440961) (lf 138001058758712) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 112163272884288) (lf 8560036937906308562980) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1008892084880932892) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 9298077843139431333934) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801122309) (lf 3219847) (lf 90169080578056) (lf 46732801122309)) (node (lf 135801968418983) (lf 1008923970718318659) (lf 891820490170613828) (lf 135801968418983)) (node (lf 117112149942421) (lf 7896017198347805163550) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 918834384776822838) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572064459407374) (lf 89620667170844) (lf 135249326424076) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 95662746484752) (lf 135255768875116) (lf 8389107757)) (node (lf 15101305045) (lf 1135002771930857512) (lf 15101305045) (lf 15101305045)) (node (lf 8389566573) (lf 9298167929425630068808) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 96767426281486) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 94568939372588) (lf 6125057705276382412822) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 819740897712603164) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118569510) (lf 918828887218683948) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112711552835717) (lf 3391821) (lf 1130533261190987832) (lf 112711552835717)) (node (lf 31339638579237) (lf 136352529055808) (lf 9002902910864219226148) (lf 31339638579237)) (node (lf 61028331806735) (lf 9371864809538799108124) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 8264961099116549947444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 85766403489808) (lf 8707691939896383438856) (lf 1237015)) (node (lf 66524279136297) (lf 783712100156669968) (lf 16376004724) (lf 66524279136297)) (node (lf 103367511432038389123694614) (lf 86866653610014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775538391) (lf 9298276005921082507318) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351717) (lf 1135014318951071772) (lf 82472901722126) (lf 1351717)) (node (lf 8523341879) (lf 1144013269854748688) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 5235015720) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 9150593979034708475980) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617434119) (lf 3211559) (lf 738675561106538518) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 98966985769012) (lf 828759098526203926) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 9297933718055750565916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032745) (lf 9150593961442522431532) (lf 8121032745) (lf 8121032745))) (node (node (lf 43432789794827) (lf 3539287) (lf 13959913552) (lf 43432789794827)) (node (lf 134702322573461) (lf 112155421147203) (lf 1107982276497424422) (lf 134702322573461)) (node (lf 5436465169) (lf 810734797835272222) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395719213236274) (lf 7896125296833490157620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429905047) (lf 13086752784) (lf 6789041407241773760524) (lf 14429905047)) (node (lf 516123) (lf 918821190502694928) (lf 130854232637496) (lf 516123)) (node (lf 1007709) (lf 9298077834343338311710) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968363702) (lf 1144026463994478656) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368103) (lf 900809546275553310) (lf 828759097989333006) (lf 1368103)) (node (lf 614467) (lf 123151745286160) (lf 614467) (lf 614467)) (node (lf 942181) (lf 136347495546920) (lf 942181) (lf 942181)) (node (lf 8389599329) (lf 1135043453861691470) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 96767426232328) (lf 286739)) (node (lf 57727112241189) (lf 1144001175226966046) (lf 130851414065166) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 138546787237904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7896017206044386557996) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 1130511269750145062) (lf 9740205138888510980100)) (node (lf 131404458762415) (lf 107214598160438) (lf 8707800033984021921814) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 7379517370382741323804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 95662746632238) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570224147) (lf 3285391) (lf 792710509358055432) (lf 5570224147)) (node (lf 65424767508519) (lf 136347495546947) (lf 129753513033766) (lf 65424767508519)) (node (lf 14295916691) (lf 9371720695450234617886) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 100060793143350) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606868) (lf 138551552344080) (lf 7305739392490930634764) (lf 10478164998020038606868)) (node (lf 2056363) (lf 819749693805658128) (lf 135253218738246) (lf 2056363)) (node (lf 9224371956932425629850) (lf 9372062969021915398174) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437688) (lf 1144052852273938496) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 10403020812) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 123151745310760) (lf 11812372500) (lf 11611234443)) (node (lf 963880284776317062) (lf 711654505716105244) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 963864884029161516) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3195205) (lf 1441947) (lf 15944059559947)) (node (lf 11879694508) (lf 116559171977280) (lf 11812503588) (lf 11879694508)) (node (lf 130306155323533) (lf 7527172387765978988572) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1135002771931119662) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10537312403) (lf 3473789) (lf 6789149491433807593480) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1135030262339436640) (lf 13288996934) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9371756724247253647390) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 9298077847537477845046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140077751713934) (lf 918820090991370268) (lf 6051198666989325418510) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1135002771930857488) (lf 8781713156148537688168) (lf 16980091061)) (node (lf 14832804045) (lf 1008905279020367912) (lf 14832804045) (lf 14832804045)) (node (lf 139104127525053) (lf 9372081006510169096264) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 1130511268139532302) (lf 13221601413)) (node (lf 130304007577771) (lf 1008913530458210348) (lf 7674584207470803320854) (lf 130304007577771)) (node (lf 12101532530700077023240) (lf 1008892084880736284) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257831) (lf 9371864818334892130348) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3359055) (lf 13153894427) (lf 918828891447050372)) (node (lf 64325255864357) (lf 138551552344128) (lf 130852890460196) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 8265096193911231774748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909421) (lf 98961281515572) (lf 909421) (lf 909421))) (node (node (lf 30238650327047) (lf 10939072528) (lf 114358336749576) (lf 30238650327047)) (node (lf 66524816023593) (lf 900805692213133328) (lf 1071986465498316908) (lf 66524816023593)) (node (lf 135804653068487) (lf 1116979577060065310) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672183) (lf 954873077803057216) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414894044227608610) (lf 89620801191966) (lf 6125057700878335901710) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 100060793061392) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 136347495432232) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 9372062994310682837068) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 1130512368188047382) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 98966985883700) (lf 11812388886) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 783712101364776988) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 9372080991117006307372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206178758790) (lf 3473755) (lf 15838961772) (lf 783713206178758790)) (node (lf 134702591025317) (lf 1008918479804039244) (lf 8707691956389057855526) (lf 134702591025317)) (node (lf 53331750395921) (lf 918821190502776862) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 9371864822732938641460) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237141) (lf 112163272884240) (lf 792716007184711692) (lf 1237141)) (node (lf 352283) (lf 1008893184392282128) (lf 114362363281476) (lf 352283)) (node (lf 614427) (lf 1008893184392675358) (lf 614427) (lf 614427)) (node (lf 9372058511608756486326) (lf 136347495546944) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540153895) (lf 918841536971112478) (lf 11812323342) (lf 56628540153895)) (node (lf 1663171) (lf 918844280247222288) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1135023662652096552) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 9150593983432754987092) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 16845438984) (lf 1204357)) (node (lf 31338833158153) (lf 98966985670696) (lf 8781695092272004923406) (lf 31338833158153)) (node (lf 1630279) (lf 1135023662652096528) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 819749694476828716) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3359035) (lf 16845684774) (lf 13490004103)) (node (lf 131403384971407) (lf 1135007172595253302) (lf 134150485868566) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 9150404801462079504412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1116988373153087534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3359091) (lf 6051171642093026263048) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 139648916504654) (lf 8707908129171172032550) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 7822203200455068467230) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 1135007169977516086) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 734173611149213724) (lf 107761535320076) (lf 12684861581)) (node (lf 4362575925) (lf 963864884028997648) (lf 134154378182736) (lf 4362575925)) (node (lf 8389402717) (lf 918828887084204072) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 9371864833728054919240) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 1130533258238197772) (lf 2483101701)) (node (lf 15771984011) (lf 138551552344104) (lf 107762072190996) (lf 15771984011)) (node (lf 1646665) (lf 7526983236581629083676) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1144008871808335916) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 3342661) (lf 138004548419692) (lf 42334217707533)) (node (lf 3691421747) (lf 117653516083264) (lf 8560118002699601379364) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 9150485866255372320796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 9298122879135705120814) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147990677) (lf 3383707) (lf 8707610875103090622472) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1144037463741677664) (lf 13960085584) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 7822239229252087496734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511223) (lf 1135007169977630774) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843357) (lf 1008895937198424092) (lf 7305577264003856629774) (lf 1843357)) (node (lf 1135011022027194524) (lf 900818886352863248) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832738461) (lf 918834384642424872) (lf 14832738461) (lf 14832738461)) (node (lf 1139548160517701820) (lf 1135019264605536332) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1071941932995690510) (lf 1105927)) (node (lf 103915728511141) (lf 95668450885678) (lf 792724803948953622) (lf 103915728511141)) (node (lf 128107132035271) (lf 6420241642551826022428) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1135001672419491884) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3539279) (lf 1130531062973005892) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 918844288233209928) (lf 828759099599945766) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 9371909845535072895004) (lf 53331750412365) (lf 53331750412365)) (node (lf 909393) (lf 1116991671687970868) (lf 909393) (lf 909393))) (node (node (lf 10671546515) (lf 95668450738192) (lf 129751499767816) (lf 10671546515)) (node (lf 136901614297269) (lf 1116978477548142608) (lf 107764488110136) (lf 136901614297269)) (node (lf 999917328870719638) (lf 900806792127774750) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421719) (lf 1135017065582231616) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413499013) (lf 783713201077731358) (lf 792724803412082702) (lf 99517413499013)) (node (lf 17114325167) (lf 1116992771199516688) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 1008916274136809512) (lf 14967038111) (lf 14967038111)) (node (lf 8523849793) (lf 1135023662652096590) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 96768029392923) (lf 11208351879)) (node (lf 61026049777679) (lf 963869287243235380) (lf 101165136543766) (lf 61026049777679)) (node (lf 7181295691) (lf 8264925057125391384604) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425608) (lf 7527082325669036064814) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95668115988614) (lf 3408225) (lf 16375832692) (lf 95668115988614)) (node (lf 134702859460757) (lf 1135019267223158860) (lf 8707745999584586399782) (lf 134702859460757)) (node (lf 6510223377) (lf 1008893184392364062) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 1135006070466002996) (lf 2007157) (lf 2007157))) (node (node (lf 1220745) (lf 116559171977232) (lf 90169349013516) (lf 1220745)) (node (lf 1548467) (lf 94560953106448) (lf 130855037943876) (lf 1548467)) (node (lf 1810635) (lf 7896161313535881281566) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 1117009263874179136) (lf 8121147497) (lf 8121147497))) (node (node (lf 88859811120682653817520134) (lf 954849988058832926) (lf 7305739393590442262542) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 1117002666804314128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1144037459110920232) (lf 1876131) (lf 1876131)) (node (lf 14167666970339759095872) (lf 9298167937122211463254) (lf 14167666970339759095872) (lf 14167666970339759095872))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 698136016963354636) (lf 1204359)) (node (lf 10920940888539839889416) (lf 13086752808) (lf 82473304375316) (lf 10920940888539839889416)) (node (lf 98531217785703672605851654) (lf 1135024762163740688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8264961094718503436332) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3522875) (lf 1130534359494672422) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 109955995164736) (lf 6789149506826970382372) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 918820090991345692) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 8265042160611307880494) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 3309943) (lf 8559928836122088685576) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 1008922877850550356) (lf 1062950678941237304) (lf 93696104730988573316399126)) (node (lf 12544200348022960848916) (lf 9297942726354516951070) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461525) (lf 8265042165009354391606) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551816850382935736334) (lf 774708756574732316) (lf 8707800028486463782924) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 1144008871808172048) (lf 134155988795496) (lf 4094074925)) (node (lf 6241820701) (lf 95661806960680) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 1135017065582280776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 698140415144149006) (lf 2483200005)) (node (lf 59926403915789) (lf 819749701120606252) (lf 129752305074196) (lf 59926403915789)) (node (lf 57729796874311) (lf 9297870667660967264284) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8265042159511796252716) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3293511) (lf 12349300792) (lf 95118293049483)) (node (lf 12282388627) (lf 123151745310784) (lf 107763145932836) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 7896125283639350624284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 9371954891426951331886) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670933) (lf 3506559) (lf 1044931879700856840) (lf 14295670933)) (node (lf 31339772813353) (lf 1144052852273938499) (lf 1107999869354557520) (lf 31339772813353)) (node (lf 65426780905495) (lf 9297978755151535980574) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9298122883533751631926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1116978477548462108) (lf 6789077437138304417806) (lf 1351843)) (node (lf 4362592287) (lf 963869282075574288) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1135007169977434152) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 9371900864724097204300) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 96766956363796) (lf 4764803079)) (node (lf 130304812916909) (lf 107214061289518) (lf 91269531746326) (lf 130304812916909)) (node (lf 114912455598217) (lf 7379472334386467536924) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 9371900847131911159852) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3539285) (lf 16845946950) (lf 25840603766799)) (node (lf 101716973740181) (lf 1135017068199903304) (lf 11812519974) (lf 101716973740181)) (node (lf 5436465225) (lf 9298275991627431346204) (lf 5436465225) (lf 5436465225)) (node (lf 860241) (lf 900818886755680308) (lf 860241) (lf 860241))) (node (node (lf 12282224791) (lf 100066497314832) (lf 8707908112678497615880) (lf 12282224791)) (node (lf 516157) (lf 774706000279355408) (lf 8781587028970692018232) (lf 516157)) (node (lf 9076798001593970114710) (lf 9371846796239801221150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 963882476215304256) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1026919682631049378) (lf 819741998096760862) (lf 91268994875406) (lf 1026919682631049378)) (node (lf 4362575929) (lf 112155286831120) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348688) (lf 1117004865827602472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040481) (lf 1144031961552699470) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 1130512369127571492) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1144021519816441908) (lf 8707745990788493377558) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 810733699129049116) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 7527091332868290822190) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3195235) (lf 1130534363923857512) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 1144026468625399884) (lf 8560181054193896308774) (lf 9002857885867424759956)) (node (lf 14027423944) (lf 6715389548831227346974) (lf 14027423944) (lf 14027423944)) (node (lf 68727329300533) (lf 9298122882434240004148) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 237595) (lf 117660831105040) (lf 828759097855115276) (lf 237595)) (node (lf 1564851) (lf 4295294992) (lf 9003074065242245660740) (lf 1564851)) (node (lf 1827019) (lf 9371900839435329765406) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 1117010363385823296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 1008893184392585246) (lf 107761669537806) (lf 127005875298439)) (node (lf 117111747322053) (lf 963882476215304208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 6715398563727063498796) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 9298276029010826690656) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 1130493675550572552) (lf 155655)) (node (lf 8486322024707295297670) (lf 1134993975838007326) (lf 9076734911060837531662) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 117653516173328) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 810742495222071340) (lf 1990819) (lf 1990819))) (node (node (lf 22541129293829) (lf 3522869) (lf 96768164585510) (lf 22541129293829)) (node (lf 97318524477583) (lf 918834390481076278) (lf 9076689879462610255894) (lf 97318524477583)) (node (lf 44535388872717) (lf 9150395794262824747036) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 9297978763947629002798) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250834952) (lf 3309929) (lf 1108016360619688046) (lf 1225023080250834952)) (node (lf 31339772796951) (lf 123151745400899) (lf 8707800042780114944038) (lf 31339772796951)) (node (lf 5839167571) (lf 7895981169550786134046) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 9372080995515052818484) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 136347495456784) (lf 1062946278478807052) (lf 1269899)) (node (lf 1466523) (lf 139646432772112) (lf 129755660517446) (lf 1466523)) (node (lf 1728667) (lf 9298167906335885885470) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 1144037459110920256) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3408145) (lf 828747552983023628) (lf 1597579)) (node (lf 3154468875) (lf 116559171977256) (lf 792724803814735892) (lf 3154468875)) (node (lf 127007083520135) (lf 1135043453861691408) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 918828887084367916) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3473729) (lf 138001864065092) (lf 13624500363)) (node (lf 11879694508) (lf 10939383872) (lf 8707610890496253411364) (lf 11879694508)) (node (lf 114912724033677) (lf 1116978477548437532) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 963865983540903982) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182836931262867980292) (lf 3375485) (lf 8560027915313891016712) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 1008923977362178134) (lf 13154779204) (lf 135801968418967)) (node (lf 134704470319253) (lf 8264952079822667284510) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513076) (lf 7896125297933001785398) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546511) (lf 85766403784732) (lf 8707908114877520871436) (lf 10671546511)) (node (lf 8389107741) (lf 963865983540641808) (lf 134156391448686) (lf 8389107741)) (node (lf 15101305037) (lf 1144009971319816232) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 9371954905720602493000) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 138000521609230) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 94563235029036) (lf 792723704437309462) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 85766202261532) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 7896125292435443646508) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3457357) (lf 1071957876786708536) (lf 112711552966797)) (node (lf 31339638579221) (lf 138546787123235) (lf 114360215797796) (lf 31339638579221)) (node (lf 61028197523471) (lf 963856087936253980) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654017663150) (lf 9297978767246163886132) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 30238650327059) (lf 107212852920336) (lf 107761266884616) (lf 30238650327059)) (node (lf 35737953542185) (lf 810733698323546128) (lf 16510222454) (lf 35737953542185)) (node (lf 135804116164807) (lf 954849988058808350) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538359) (lf 9372080996614564446262) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 1144003926019784732) (lf 8559964868217642598414) (lf 29140078370853)) (node (lf 4228243487) (lf 100059853537296) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 116553870213160) (lf 8523604047) (lf 8523604047)) (node (lf 1148555360443678910) (lf 9298167931624653324364) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 747682760361295894) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 98960543318068) (lf 882802294054748182) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 9371720694350722990108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 9298167914032467279916) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863667727) (lf 3359067) (lf 16846028880) (lf 43433863667727)) (node (lf 103916265447589) (lf 112163272900684) (lf 7674674288259443916838) (lf 103916265447589)) (node (lf 5436448841) (lf 819741997224230942) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 8265060178308352278580) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 109955995164688) (lf 792714907673067532) (lf 118209782145171)) (node (lf 1007679) (lf 86866653331472) (lf 134152767569976) (lf 1007679)) (node (lf 778315) (lf 9371864810638310735902) (lf 778315) (lf 778315)) (node (lf 9372063017957968232630) (lf 116553870327872) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30239724216359) (lf 900827138461597726) (lf 882802293517877262) (lf 30239724216359)) (node (lf 680003) (lf 136347495432208) (lf 680003) (lf 680003)) (node (lf 843811) (lf 138546787237928) (lf 843811) (lf 843811)) (node (lf 8389599297) (lf 1144050653250650190) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 138000521560072) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1144021518340046878) (lf 134149948997646) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 139646433083408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8264952087519248678956) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152082650513412) (lf 3178809) (lf 891803996086911014) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 954863187500105782) (lf 127553416003606) (lf 131403519221903)) (node (lf 100344237589254090412032012) (lf 819740899323330588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 954858784151830574) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3375473) (lf 7674476113383164837896) (lf 12013707411)) (node (lf 65424767508503) (lf 138549404860494) (lf 130853024677926) (lf 65424767508503)) (node (lf 16309215443) (lf 783713200876404766) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 963870381587300406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606860) (lf 139648916504592) (lf 7674674273965792755724) (lf 10478164998020038606860)) (node (lf 2056347) (lf 94562295316496) (lf 127557308317776) (lf 2056347)) (node (lf 1810525) (lf 9372080983420424912926) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 918844280381472840) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1089541) (lf 3522833) (lf 16845471756) (lf 1089541)) (node (lf 15772000427) (lf 123158389325864) (lf 1062946279015677972) (lf 15772000427)) (node (lf 1035937878814244998) (lf 6346391615862070296604) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1008900880973955116) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 3227973) (lf 2056368) (lf 15944059559941)) (node (lf 1450158) (lf 116553870237760) (lf 1044931881579905060) (lf 1450158)) (node (lf 130306960629957) (lf 900805692616146972) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1144009971320078382) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 3506557) (lf 7674593206973476683784) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1135030259721961539) (lf 1044943977013116998) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 819741997895434270) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 963870381587415094) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302685) (lf 89620667285532) (lf 6124985643284297842702) (lf 1302685)) (node (lf 12684992669) (lf 1144009971319816208) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1116991671687872552) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 963882476215320652) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 1130512367651176462) (lf 11074183301)) (node (lf 95119232770189) (lf 1116987276527599660) (lf 90170020102166) (lf 95119232770189)) (node (lf 114912455614661) (lf 1116978477548240924) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 963864884029276204) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3408207) (lf 13154607172) (lf 918828892453707914)) (node (lf 64325255864341) (lf 139648916504640) (lf 134151425392676) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 9371900838335818137628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976913) (lf 954862082686713908) (lf 7449976913) (lf 7449976913))) (node (node (lf 47832447049751) (lf 13086556176) (lf 8560226073697495678984) (lf 47832447049751)) (node (lf 11511308765289750364200) (lf 85767141687312) (lf 1108016362028974190) (lf 11511308765289750364200)) (node (lf 122609976533143) (lf 1134993975837982750) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440087) (lf 963880277192015936) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274378863047984037892) (lf 107212987236382) (lf 792723703900438542) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 954863182198259728) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 138546787123240) (lf 17114603743) (lf 17114603743)) (node (lf 8523849849) (lf 9372081008709192351820) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 10403102742) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 98961281540148) (lf 1044931880640380950) (lf 8707709976289488437388)) (node (lf 1663051) (lf 7379481341585722294300) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 6715425586424339398702) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 86871016292486) (lf 3539291) (lf 16846258284) (lf 86871016292486)) (node (lf 134702591025301) (lf 1117004868713644108) (lf 7305793449980110340134) (lf 134702591025301)) (node (lf 5436448785) (lf 86866653413406) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 963869282075787316) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 10939383824) (lf 82472767504396) (lf 10134659209)) (node (lf 1007659) (lf 1116979577059786768) (lf 8707800059272789360708) (lf 1007659)) (node (lf 104576584825608356753915930) (lf 1116979577060179998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 138546787237952) (lf 2039929) (lf 2039929))) (node (node (lf 30239724199943) (lf 89620801503262) (lf 1044931880103510030) (lf 30239724199943)) (node (lf 1728707) (lf 109956397858832) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1008923970718318632) (lf 1925349) (lf 1925349)) (node (lf 991329) (lf 9298167936022699835476) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1044920334828765192) (lf 1335429)) (node (lf 57728185999397) (lf 100066497314856) (lf 8781713106670514438158) (lf 57728185999397)) (node (lf 47834058006599) (lf 1144030862041055248) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 7379517379178834346028) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3391803) (lf 1044926383417786406) (lf 13490004101)) (node (lf 131403384938639) (lf 1144014371850010678) (lf 135249997512726) (lf 131403384938639)) (node (lf 114912724082885) (lf 9297978754052024352796) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824868412175078228012) (lf 1135002771931004974) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161436819) (lf 3391859) (lf 6124958618387998687240) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 139646433083459) (lf 936849889374634040) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 7895990176750040891422) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 1144014369366474806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386137229) (lf 711654507528044572) (lf 108861046964236) (lf 103914386137229)) (node (lf 4362575917) (lf 1008900880973791248) (lf 135253889826896) (lf 4362575917)) (node (lf 6510321693) (lf 1008900880973791272) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 963880277192065096) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 1071941932861472780) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 139648916504616) (lf 108861583835156) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 7822131141761518780444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 7527172396562072010796) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3162439) (lf 138004682637422) (lf 42334217805837)) (node (lf 12282405043) (lf 117660831105088) (lf 8707691955289546227748) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 9298059818845317169180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 9371909855430677545006) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295474325) (lf 3408255) (lf 828759097586679816) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1135043456478969976) (lf 1044949474571255888) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 7896026205547059920926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440148023) (lf 1144014369366589494) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033680028) (lf 1008892084880957468) (lf 81373390077966) (lf 15033680028)) (node (lf 1564735) (lf 918833285130780688) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 100060793061416) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 1144026463994495052) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1130534357884059662) (lf 1006706695)) (node (lf 97318390243469) (lf 95662008434734) (lf 7231871356900223533078) (lf 97318390243469)) (node (lf 114912455614601) (lf 6641602571436743295004) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1144008871808450604) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 3375445) (lf 1130533261996294212) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 109956397858883) (lf 882802295128490022) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 9150593952646429409308) (lf 5436465229) (lf 5436465229)) (node (lf 893033) (lf 1135006070465888308) (lf 893033) (lf 893033))) (node (node (lf 12282159251) (lf 95662008287248) (lf 130851011411976) (lf 12282159251)) (node (lf 16711622839) (lf 1134992876326060048) (lf 108863999754296) (lf 16711622839)) (node (lf 1108007568553951382) (lf 7822320294045380313118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 1144024264971190336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 810737553727979550) (lf 7231871352502177021966) (lf 125906229502117)) (node (lf 17114325151) (lf 1135007169977434128) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1135017065582231592) (lf 17114587295) (lf 17114587295)) (node (lf 1040505) (lf 1144030862041055310) (lf 1040505) (lf 1040505)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 138000521789476) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1008905279020490804) (lf 7305793441184017317910) (lf 11142112669538808283150)) (node (lf 5302214667) (lf 9150368772665060474908) (lf 5302214667) (lf 5302214667)) (node (lf 136355080093896) (lf 8264952088618760306734) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 783713206178758790) (lf 3473761) (lf 16846323828) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1135019264605519939) (lf 8781532975879558823974) (lf 134702322458773)) (node (lf 123709085556937) (lf 1116979577059868702) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 1144013269854961716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515669) (lf 116553870237712) (lf 8707601870102859120652) (lf 1515669)) (node (lf 1548459) (lf 95660598951952) (lf 134153572876356) (lf 1548459)) (node (lf 2056413) (lf 8265096195010743402526) (lf 2056413) (lf 2056413)) (node (lf 8121147449) (lf 1135023662652096576) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811120685952352403462) (lf 963859941058854942) (lf 7674674275065304383502) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1135017065582231568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1135043453861691432) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 9298276023513268551766) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 698139315498287116) (lf 1335431)) (node (lf 1400875) (lf 112161125400616) (lf 792723704303091732) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 1144031961552699408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9150404810258172526636) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3350935) (lf 101166881374235) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 109964249595968) (lf 7231871364596804927524) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 85767141982236) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 9298059828740921819182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 3342711) (lf 6125057697579801018376) (lf 46731190509587)) (node (lf 135802102669491) (lf 1135023665269669972) (lf 1071957878195994680) (lf 135802102669491)) (node (lf 12544308438262509879316) (lf 9371729702649489375262) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 9150485880549023481910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960965571011592206) (lf 810737553593761820) (lf 127552744914956) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 819750793317302288) (lf 135255500439656) (lf 4094074909)) (node (lf 8389369933) (lf 918829986595848232) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 1144024264971239496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 738675560569667598) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 94568939257900) (lf 130851816718356) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 9371657643955939688476) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 9150485875051465343020) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3342663) (lf 16845832248) (lf 112711552835723)) (node (lf 16308953267) (lf 123158389325888) (lf 8707745998485074772004) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 8265060165114212745244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 9372062977818008420398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 3211649) (lf 7674674271766769500168) (lf 117110136348821)) (node (lf 66524279136309) (lf 1144052856904466556) (lf 15570698344) (lf 66524279136309)) (node (lf 12618104422856248672326) (lf 9371765731446508404766) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 113038991888536552793096246) (lf 9150593966940080570422) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368227) (lf 1116999920441557020) (lf 7231799294908138962958) (lf 1368227)) (node (lf 8523358271) (lf 1008905279020367888) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1144014369366392872) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388959) (lf 9150548943038434689100) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 828743703551475732) (lf 1543626759)) (node (lf 130304007577741) (lf 1116988376039227438) (lf 8560036930209727168534) (lf 130304007577741)) (node (lf 128106595131529) (lf 7895981168451274506268) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274537) (lf 9150548925446248644652) (lf 7047274537) (lf 7047274537))) (node (node (lf 43432789811215) (lf 3359063) (lf 1130531063107223622) (lf 43432789811215)) (node (lf 134702591025331) (lf 1135017070347386952) (lf 1044931881714122790) (lf 134702591025331)) (node (lf 44535523123217) (lf 9372062967922403770396) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260479568) (lf 8265042163909842763828) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14429708439) (lf 100060054863888) (lf 8781695088973470040072) (lf 14429708439)) (node (lf 499755) (lf 819741997224149008) (lf 9002947957855609290808) (lf 499755)) (node (lf 778333) (lf 7822338308443889827870) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 1008918473160097856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026915284114751620) (lf 89620801388574) (lf 8560036925811680657422) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 5235015696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 1135019264605519912) (lf 15101321425) (lf 15101321425)) (node (lf 1040449) (lf 1117015860944044110) (lf 1040449) (lf 1040449)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 11007123492) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 100059853537315) (lf 108861718052886) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 7379508363183486566428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 819750794927980590) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3309923) (lf 1130537662458789992) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 116559171977294) (lf 8707755006783841157158) (lf 9002839869819446395028)) (node (lf 15034097868) (lf 774706001621647390) (lf 15034097868) (lf 15034097868)) (node (lf 68727329169461) (lf 9150593965840568942644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 123156241842192) (lf 891809492638416908) (lf 253979)) (node (lf 1564843) (lf 112155286634512) (lf 114362497499206) (lf 1564843)) (node (lf 2056415) (lf 9150548917749667250206) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 1135024762163740736) (lf 8121032761) (lf 8121032761))) (node (node (lf 819750800901554310) (lf 1008913529518686238) (lf 7674737325460087685134) (lf 819750800901554310)) (node (lf 125907840344261) (lf 1008918473160097808) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 783720897457799212) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 9372063005305799114848) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c18d86b309a22334409883f121e249c0c683510366350a1a8c3f10b4e12f4345835088eb0ee46e543518016000436f940d0f4e184416783f706a222b4492889086c33e1c6ec8f650613169c27b84b6824f0b6446f84830ace0f0c1dc83c5076e03fc041808500b2016c02e8057001600140008127110e1e747af85cf0f960c6c35984d1119a204c4878309017620843fe88af07ee184430a86de824f0b6446f84830ace158c23783f107860ee41e283b706ce0d7407f80850156017402b800b000a0004a17879d024e02ec41087fd115e0fdc30a86170f4e249c40988cd09a21acca024127815602141e283b907e211bc46f942f0f3a0b642b383b701fe020c02c805b00ba015c1b085cf0b4e1f2c18d84bd0d661a2c268942b024d0d860558085078a0ee41e183f108de237ca17879d05b2159c1db80ff0106016402d805d00ae50043e5831b0d661344466881306131a44093c92710de158c1b3836306ba049c12082cd0f4d0b6646f848306ba03fc04180850156017402b830927de11d42b3856308de0fc41dc83c500b2017402b8361282a204c487880b0f3a1fd41dc83c5076e016402d805d00ae3d7c2e787cb06361acca0682d88feb002c000941a85b31fd449f89410ff61ff4456889305b1202e02b805d00b601641db83c507720fc42378361282a204c487879d0ace158c405881f0b9e169c3e5831b097a1acc345940c903f5054409890f0f3a159c23783c3076e207c3e5831b0d66503434594091be5207e2b885d7097a361c3528d0890170f141dc83f106c2016402d805d00ae1fd449f894110161fec3fe85cf115a224c18d82d985b20d42405c3c30772016402d805d00ae24fc4a087fb0ffa22b444982d906a20c6c2eb8cf486c33d941b090011cd21916352940886c3169c25e84b709ee3eb43528e4285b3002c00083f707ea185c30d812305b10c260428483015603fc237856711be0d84184412791ae21bc241856b0ac60d8c1ae800b000e0014000940b048202ec41087fd106622bc09383f707ea185c28f436187e20f0c1dc83c5076e017402b890f10262334a1884d0861301642b5856700ba015c07f943309a2234440588e10a8224044678809122e237c23a848308de0fc41e183b9078a0edc04280ab00b633cca09879d0612207c7af85cf0f92509c3a59435281a18541b3836100b601743bd86d70dca1912a1accc10362358aa13ccbd0362358240fc05700ba016c02c80ab01fe159c04283c507720f0c1f8846f0906237c679856b28661344468880b11c21504a09881f281a1a2ca0484bd0b4e509aa06c77f0dbd207e0558085078a0ee41e183f108de120c46f8cf30f3a0edc40f868b097a50342b887c8a867237c241846f07e20f0c1dc83c5076e021405594318d6633cc3ce94058f96173ca00c5d71a9533cea17888691bf1fa42b3805701fe01742b185dd11e6204c46684d111be120c0558cf2a7ff18d49ff4cf38d660d74041805d00ae50c49f7846f07720f14041805900ba33cc7b283f1078a020ca0283b9078a5002a18c05900ba0f0c1dc83c519e6500aa17cf870b4e12dc27b8f56a85b06042db8198a85724d4466491b9162243441a490b9236242aa14c6e70e49509e2da8cd8a84b169c25b541b8c2a506c34b48879f92359c0d88cc490232044443481f89060f0c1dc83c506c60d7407f8083010a016402e8057001600140009403282a204c43787f5127e1fec40f88ad01760fdc30d8240a82b159ca0a54238b520eb4a10c79b0f69507e49288aca83b1964102541b87ee242c48d88aea83323cca0bc93511bd505646688df19e61acc268541387860ee418d85d30bae3522a08c82d11e9503e40688d290e324ac43848fb90162382322c64511f5503625e94090b6a33743a58cd286371e741db83610f921f2c39886b306361344446892111a1500ea018d5099e715ac2b383c3076e1e743e387cb0e62174c2eb854519e5502e00580090002186c1fb81d1116722cc478885ea81316cc25e42d986ca0d841ae82d9031a501e4428921108523ee005800900020fdc2f588fb1155501625e85b31bf5500e0d78caaa8033e343528e348f8f1e743e353ff8016000430883f70cd222b44928904a7fb060c0c380eea7df02c49db81030abe158c41793ef09954fee33e86a88cf3192433746778cee17b433c53f98bf217fc36053f78bda17bc360492fa77224ba0a0c141081214e2488c80d12214fd61c282a4a7e707040e18390a7e3158c41784cf27df204446a53ed845609aa9f5c47b0b194fa63cd83b10d4a1eda9f3c06b0132004c07753e580e603ba9f1c3b927954f86406882b02052106451882d92562102407c80f10594f7e45188839256220a9eec3ed07de16329edc49b0b194f66283851ea7af0adc9e953d587360e6465b53d384560ea41c853d182fa168c0c653cf87524f36157826aa7970ad418c53c98c5610429e3c857278b248c43146c98156040a363c6c70bee1b22079c0f3003603d2440c81111014f0e49d887d922621f243cc93510f14f062848532925324ac49453bf80d603ba9dec8a1277724d4425485391f2214a499c935126523ee49188faa773203c42353b782fa02c40c793b582064ece420892b104d4ec630085ff0bde148c28980150825392e9d88e4b01662e629d8c0b1016e30029d7c4790969) (ReplayFast.packedGroup 6 0x20360d380f2900f115431ac64b115d002631a8611001200049ff8669016a24240e7827f900e2182054c1870151001e142827f072100161828005101a001c0d984fe901b03fc02d805d00ae203445888e123fe0a1c97c48e180aa22bc32c930291630fc407f805b0102015449f9302901b016c02e80551161001e0028007101a13f402b805d00b601644708455120246e48e382890da24722480c05900b60a3c14392630da2497a470d1c1050e4962406c007000a13fc2f085df09fa0fc4182805b00ba015c0408055101a238449f91d891c3016c02e828725f5203602a805b060a203402b91dd07e20c140408055127d20369fe828701de1ff4011816b0637152484a858c800f001402c805b00ba015c02a800709f60c6c2f085df265a01541f5880d0859001e02b805900b60174003926914b24952003c305000e17842ef890100b6015c02a83eb101a05ac21980230cb203bc8ea480d8a9201544a090af0b1a47b43fec0a501dd001e27f800587e20c1407f805900b6017402b808100aa00143fe80071042069c0af880d23fe234e1f5842c9043470c143925a901b069c4104007800e49aa3fec1b30a020fc402c805b010201543fe893f24b91ff61f8805b00ae020402a81a7127e4772005c36108d1001e0d3815f23d21fd48ea400587e2001c07f80850156016402e805700aa001411c80b10ffa06d42d3800b096e11ec0779202801713dc2ef8c9b186632bc0bf819d0b921f7c4288cb9101a002a3fec30505624cd43fe8500915f0fac21747fd836e016493685b503020fc402d805d00ae020402a816d03320dcc1bb837b127e4b6414e86510b6a060402a83eb0866153c2a4858d08f603bc8f6400587e2001c18280ff01060214055805b00ae020402a8005036a1ff4624830909ee11ec0778821927e476a3fec5a707e2020c042805900b6017402b8055208a05f427b85df1b82374c67585c9033a21443ef880d0016376218dd26907d6238205dc6510cb20a72005c8d30f3a0f5418d400589020fc418280ff010a02ac02c805b00ba020402a800b000a00040db8181031216d405d88210ffa22bc1fb86110c3646bc1d7819902da33cc8d884bf04b249328d8c501127e496422a925e927f06fc49f4cf380b2016c02e8055266a49a492a8cf311bf0fac46f51af85624cd46798500a08b12dc23d80ef23fe221c8ed4cf39202115499f4a59a376115414b926f0da249c24a0d3fd208924fe102864d0cb211a2425c5bf0b92394241ac8351095245e265890fa81e2142480c3f100b60174040805525b206fc23488cd8c9a0812458d32b25b6221e32c8813837e0812400c79d0f9504a633e86c0800f03fc041808500b2016c02e805700aa001c1e183c107720f141db8305025233a223ac7e91a9d0b6614391be825302ac09488011d323a2452a8a591bfe175c0d78c6d01663a2c16c840108ea204c404c79d040e194c32b87cc88eb060c0d38155005a08b444342d988ea495c16c9276900322c4404880107d22334470d26924aa237e32c842e919b069c0af842d23d120ce32b8204825302c44668801106604a2466c1af193520ce05888332805204e92d844f24b111d60d3815f23f611d48eb480b837e081a400c8091016069c400480ba4d6113c9344809a3ce069c9334801a3d6113c8f4431b89a21acc3e5400787860ee40418007036633a2093c1b3036a30c2003c00701060ee46e24007800e049c1e183b901fe02ac02e80570636352c0db8cff101606041d78d470b6204dc0cc431b824e0fc41e083b906ce0d941ae80ff00ba015c18d8e930b7a202c0d784cb1d1e31b446688cf0166165c40988091d1620fc47485ad11bd0c6e09383b9078a0edc07f808300b2016c02e80570102015440080b31162238418d8abf120246ec8f491d502be11d2480c5d70f3a069c92a82970f950c6e2eb879d076e0d941ae85bd0b2e132c46687c90f960c6c409864f067220fc0c6811b02f6069c0af836123d123861f8836706ca0d747c38f650b7a202c2cb84cb1ef2233446785ad1026202441f88e911bf06342b7811b0a0a14c2458c8331ba1224e4668835926a23ca419c5d70f3a060c3e487cb0c9e0a3c14481ad23b2057c1b0480181060ee40d78c46800f049c1e183c107720f1407f8085015602c405a805700ba2004003940290030fc41b383651a96350c61885bd101616d40c084cb1a8e233c09b8809033214c447483b30a0a353c2ca856e800f001c094c1af18d9001e419805900ba015c02a800b000e00040d78ca5135226944058ca107ea22c440088350252224c8dd816d2361224e0d380e9103e486a419c5d71065221e23d80a89067060c1db805900b6017402b80550016001c00081af194a26a44d2880b19420fd44588801106a04a441981ad02be05b48da8475235d20ce0d380e9050e486440fc131027600b2405c5bd0b22132c466881311e61772322c5ad0a61120e32a836187d610ca093c3f107720214055846f0906049c1b08f5906123d2a1b0c12707723dac2418127077202ac1b0846f07e23d6471487e90c8a3dba3fac3eb08eb196421943618162049c1e183b91a8a06bc64f4351837e0b6632c8206824f120c2b3856308de0fc41dc83c501fe020c04280ab11be0b64093836108ea173c3ce83c307720edc1b3836506ba016402d805d00ae)) (q (ReplayFast.packedGroup 6 0x7d40a9890d90ce20ee486883a860701dc21742ff86060dd417f540b80fa5072a02c45b2807188433754018aee15c41e887c88e5f1d344064729837a012c0ed46b18e5e17c439446ad8d6217bc35647cb86f60dcc3e553ff89ee169c25f53ef925a21ce489887290ef22a443b53338c6e19a2997c22104f54c9631781e28a4b14942c652ff813e032297ec6e70e4d4bde373862b0e4d4bce1e6832ca5074a0c9c7528789ca4a1a96cc77f24114a1e07086b924093ec627284f509de3ec2942d393271e1b2c9c84cbf816a32fa484c89f12114a0e9ca877d26b14a0604f80eca4ef4fcc1c886ef05811dae373872a8ecf1d9c2fc876aa4e34ce499d86cb266d081e32b8206a4df0fa42d285a7082522761b888a9113949a618c8939111b24844465267813e032a931c1870302032a930c50b0de5497e04f80eea4b70704116802ca4b30c340fa5257803e182a926c643083b0f8c20e521ba7561df49b4521990ba24664868918a3ff0adc1c847738ee64d828fdc1bf0ca6182a8f4d3c51029479e1bc858ca3c3249440b4903a78a240a45bc8b71246205218dc01d0635236e49088daa3af182c3cf86ed0b194726323867087ef0f841fb51c78af2162c25b41cf8372073a8dcc79f23714706362822b072146fe1268390a3731ba42c651b58596184c01e81d0911f06ec032830b03e6218e1a788631246223a8d8c22b014603b28d7c7210f6517560af85d50359034e2eb83d70f95033e067801301a542a62768102a13b16b41fe84b6a11f1e742e9875f0f9142360bf83c701ce068a24ac71d0e1a182a248c4910ac6125282bc79b0b5e1c4c3db50558a86411647d884ea08341047c390438fa23e12820c7df0fd640023dac5b30f69374e3cd87b30f6a1b9c312860a99d706f4022862d05da0782657c05108191fee40b87f9801e1fec3fc4c498d0611fa219c07b086525063ce87430f9215ec379443387d6154432a84328a530f5416c43218c42102a0ffc6230ce5020e30981ce80ab06fc1908204800b001402c852900ba015402d925924d2015c8e08287085a4a0404192850ca61b1433e86d72505020e00280590a52017402a805b24b249a402b91c1050e020c2169281037e080c32b8775250d020e00280590a52017402a805b24b249a402b91c1050e10b435981bf0106080c0ff8657250e1eec4068df911630d5c3c8480d87a21f1a294c05b0a52001402c925c8fb319543c847cd8cb2153e0df82028a5319640df8055040614a4143800500b2015c8e24529800a016493644a98a4614a42c640f58bb606da002c00500b6017497d800501ea22c2216c1bf0c9a080a07ac055034e10b414380f4885b001402e932c8637008c0774005895203fc02d80052605021615f8390801316b425d40058952016c02b91dd0f9a05cc25483eb000a020c02d8055034e20343fe880727fa0a2c1478009010a10cc32a92e926161de498940858a9e15440b2808505b236fc2f087d91b7102162a7831a801301540d380ef004a008c00987cd101a0a3c145880702e612a41f580050106021402d8941086610b40b585ed0caa113c19782b703c24c3c98592f100124a8a4a0c055100e05cc2a8816511231e446dd4887856e0cba410c5e109fe16d40db47cd8952016c96e44fb90b22242254c055110e19641f581650865128e7258cc1016a318a16cc79d0f99001618280ff00b2016c02e805700aa001425182d9238249a427d925885b30c1402c805b00ae015416c926b24b620841a842d9860a016402d805505b2495c22788af0ca2498c624926100b6016402a88070d96497a16cc05900ae015432c835111c20b6493344a3860a03fc02d805d00ae015425484a323fe4cac97c84fb850e2402251c4a900b6017402b8caf23b2203402d805d095232bc96c800525de016c02e805723b20a3c98084a30bbe33ac97f86cb25fa116c28044a3860a015402d805d00ae47640d380ef004605ac00987fd051e4c041f49091211e13ec97e84a30a121b2c4a092fe89f70fa422d862109f61044679c5090b190bce17182f3072132be1828055037e07fc25488b1050e0a5c02e84a9000a4c9499981a7037e0c1402a80ef0ffa004c011816b119a017485590a9265e32bc25185df0d964cc4675c4a509fd128e251858c995f0fa428486cb2662250631384a50825128e2f084a309fd12a6002830501fe016c02b805509520d444a0880d23b525061828351101a475c8219041089e0fac457842d0bda17dc2a7854909f6163424b847f0026103a27dc5e1094613ea254c941000a03fc02d84a92605296631384af082512a602d805700aa296425491d7089e016c02b8055100e22bc8ef865123c61b2c8f08c49894a13f2254c3eb060a01540d3828f01de1ff440393fd0026008c0b5854f0a9212a422788af0bda103c25284a30b1a427484c86cb213512a697b908d25e6163436585e109524bd252cc3eb25ae421c8ea9089089e069c07787fd115e10b400985ed0a9e152420784110b5a16324a0c305110f01544434831924a20c249fd05720aa1632470c44f115d21863178053081d12a625484fe800b0014182805900b6017402a886111c24964480c1bf03fd2386182800510c20154182835100b2016c157925490c3218440688b090b3249442c48b180ba015c900486180aa0d4402d805723ba) (q (ReplayFast.packedGroup 6 0x2f32a6ac96f09b625faa69c5d70359533e3238621299d53462e785e2a2e74acc17f9173098645d491192cf01f653428b9d17324424b0c96280fb098a53461678bb8a99f1e0433754cda0fe42042c654c9a58e53240389432a99711ec054507da0f641f42c654c9a58e234ca1954c786160c3492954c5900621a2a5fc61d0ce5528e050849f1891525e926943b2885520e313840ea8e7191c0945433a58210f496454278af614caa0dd2af27c7084494d53b7851246be329854e926b4b0421b92bc9257196421849238c9610c23a0c6250e8124869ee94968ab7193c2ad49158c9e528a489c05b283523fe220942691f30e8c9db40938c72024a478c05b290518fe033863e901306fc40448ef87d252fa476c3e9286523ae03494728ee71dc43b940838372020a464c79b235d05062d68140831b05f40c6419d82fe06720d1c17f03451e9e3ca87a6839b06e40e641d38372074a0e8c1b903a1063e0be818e832305f40c8418b82fa062a1fac3e107e90fee1f083fa91530cec9f141a582fe06920d0c17f0341067e0bf819e83ef06ec0fb441f87c6107a0f9c1bb03e51ef63cb87bc88430f8c210485591522152424c8a9109120be454882e913f23e44644805913e2012401c8f1100522f647888bc907b23c441e482391e2208a463c913118d20ae489882a91832484460488592422212436c92110d9226649588988fff24ac3ff48c592562312372c9350dc9226e49a889a911324d444447f792461fda372c9150dc917ae47f85ea8adf23bc2b748e991d615ba473c8ed0add226e473856e913323a42b7437191360dc244bc89906e11ffe44b8370801f1ffc00747f78fee003a401c803001d2016402800e883b190c03484c30839530e328842aa8f3018ca3c544380d2510a19ac3eb06690c0e1f58302a64b06f499252618f3e4982926c06924991f2e2e787ca8bab060c2ea4c4987da31223dac79b0f6942362e4908ca36b085c8da4caf87d232ba52cc3e914b10c861f4832080ab01e402a54c18c9a07fa08cc18502311bce3cf86f2846f070411b47c58f3a1f123e4c79d0f9108060df820088ff0fb423f4199830206620f1c1bd03c507860de81e083bb06f40ee41df837a077a206c3e90819104e1f484128d131e8434447b38f361eca3d8c79b0f611ebe3cd87ae88630fac21842c183860b02289c3ef0a25076e0de81da835b060c0d647b78f361eda207c3e9081d102e1f4840aa91b1954a46544180f25102216c0750859423e1e8908e81a71e74069435180fa0d42430c3e910c14fa62d993e8a97f129c20754bd870a0dfc19754bb8a12154aa5cc155005909be373876c840701bc0df8287040509a6134837704dd52de0718150a96b195445754b380e222baa58c023019152be03894ad8ca222baa55c67d0d4d0ba631382e8a9530abc9e982b0a7af0f349eb4847908e0dc447c889a90d7227c435545984225162a53c47b097552962e98528a9470fa437394330d7a1db2a0ac2112829024e10887790126240c33454a1837e0c8c32b8200a93f23d446cc92b11b1527601b808ea937066c0db549990820f7aa4bd1b90b1a0454289483384be0ac2295c1110b1914962958524865701e40df832b10650fe61f083f883eb06ec0fa5459837618e4a2c5495875a0e42a49c64f2899081e03c81bf0656081aa48c07706c1523e28e943fa87e2362a2bc67f0b19242612983908feb01f43fa481b9212206a2a6c54d28ad52361f5807b0aa210c2a09c0652825522e2d68532a913191c3395487a8de19caa42c0470131520e1079481861a218c0494895926a22541b8547f85060e42a3ec6e70ec551ee30e809082570b3c28c812aa8f318ec263841ca8ef17fc3625475875a0be2a39c30b2885502e0328641282510be1f5864b08b210ba48ec1bf28151cfe39f891d10d523363a983328a7306fc46645358a6a15cc29c54718ea61562208c3e9082151be2f786c4a8db160c2be8552a8d70e1414d546980860262a33c3770535500e22f9402a8cb054c4558837924620daa2cc30b03e90ba61f4804d28b10b7617482dd0721024e0dd8092a8c7092c15854618c421192a2fc10902a551760d380ee885b0a1c216545b8bf617f4016543ba87622f2a2cc4b3081d12c6258849f0b19515e2a3858ca8ab064c02480caa8a706ac077542f8c9a19c28dfc7430c1524963758390923f1144339491d913e247a47ec92511fa17aa3a0c6a70d561eac8df463f8c7e0f8ca17853d117a1d04478891ca8a319243385259915a0232068c02301a108160df82048127190492c40918cfa1aaa000c0910002024aa27c61d0ce1513633e86c4a897191c362420586ae0812a1bd4370d4d5126416884ca3c308cc1c848ada3c222b2a23c197028551160dd8641062607d2a21c1bb0c8607d2a20c64d00a950fe49588f50bb950f6028817aa82b0c2c3be82cf10c65052125c25b04960e42a1dc8f110d150e62be84b4a86f17fc392455b8eca1af430545598ab215ec2ad48df80fa237aa1ac5090aad50ce373862b0c1550c6a188152a7930fa49e45431907622eaa17c63f0a7a107aa13d33300ba241c047881991e2206219ac65500e210c2199c33306fa0cd2a0ec61f0f0e19d28dac1b9236950560dd9414a83706ec10781f323d2023aa0ac63900ca07d2215c3eb0855504e0dd81090616) (ReplayFast.packedGroup 6 0x165caf355eb8112041aaf4c42308c5091e2c1857d0aad090e123835f0485579e1d180b1031d579628084b8abc716c438995deabc319fc23f55df87661ecaad1c5b72b45577609a82feabb70e5cad352d3a2524b4c10992a6abb30f54151c74b0ba61f2214fc2a306fe0a7aaebc507113557063af95c0abab04dc29855d38b9e57461ea8800ab9f4c84a9692a8ab9b18b40ef55cb8cae0802ae4c6ff05ad571e2888118ab8b15cc2ab55c380ea2402ae0c165066156fe44282d4ab7b18a40ef555184f6554426755bb8dda144aadcc6ef2a7d56de44a886f048156d6ad6827aab6718a40ee55b18e9a1f22ad7c6b904f556b6429887eab570da416a55a98c5a18a43db55a784420912ad2c6950b3e1e9aad1c3b3284156862388492ab3f1c543d9559d8c4a0242acdc1f925e5566640185eaab2f19f431286a6aafb16a41d885cf07a250843e488010d3655f2acac2b705f9564e389958aab2315f425d558f8c4e104246ec81111b956362c184baab170ec4ac4c5a90f65561e238848cab0b04f42995583911a213aac0c62b081d55fe3298200aafb193c6e9557b8a1a0462abcc20b25bd55de42488dcaaeb172407381a4aae704d417e55718a121552ab7c1e7062d55b623884ceaad701d40165569921e133aab3c655085555962e4814f082e245c0d25563870a099aab0c5090a5d557e2b3849291b7236c28d555daa9e123aaadc39d0b3202dcaacc1230321555eaa78190aaab4fdca4455538c9a0802aa8c88111a9553e4638844a9671954a59554d88fe1632a41c5330a5e0144a41554ba81e132aaa4c62303b9551e03d88d2a15302d406e81a3215255164158850aa87188caa0c04503bd500e22c9402869f1864166834ea6fb187c310937c83e7190c0f954958e561c9415b9494aa7f043c160480b80ea202aa9ec3d70bae1f22a9dc5cf0f9154e603b94acaa6f191c0ff55358f0e19c20a8c51902a154cea1d81f485e7004c05182f303c154c6267940f11cd537e03a94deaa5f22544378244a8ef17e4a3b552d8c5a0772a95c62f00a6077aa94c04b03bd247e310891eaa2b18bca8a55278722549637582c0a88f0124a2355238c5e014ca7855218a9e4f5c409551f809e18b417b81e0aa3b0134206551b8c5e014c20942378d0a08da088c1110a2554662ff85ef0e55545e17681e0aa2b014c20853db892e1632255c4ab27b55176039945caa27188422d88eea9930144a6448ef809a23baa88c5072a1f124c46388e6aa1b0bac0f04619859a1862a85c07b0c69542630d83f68c3318640e855078fd6375aa82c13d05f9540e23c868889f70adc198434f89f60d3aa79c1a700e6497aa3cc64b0ce522de03c94f2811b00c407c805728f222dc0465501808a53fe31681e0a9fb0adc1e68330a9f715c42ab54f98bda22baa7bc04500de53caa7ac62303bd53ce326862329e3204c2a781e127ae077aa77c62f03c153b61bf826aa9d7118433954e9808e117404c54e784ae077a217c071085d53960388634a9c701c422c8098a9c3011c22f8098897f0a3c07844b9897215d425f480b852e194c40554df852e46ba910d221249d52de383860a80c7018c03794df0d6652daa6fd2c70daa4b3244bc873112d537644c88f4a9b30adc17c54d58cae153aa67c2330c15533638d8719082552de95693b7259951662968412a58717dc35348058c8e513a031d1d12546018c9618435258e5164a66841d117e21ac45d883b0c860f8c03081bb02f205c40ba92b3249e488c185803f021207dca5b8804a99b018c22f92bca98f187ca4bc64928fb1e04338545980c64b0c22c92c0a86717442f1541b8b4e178a962c3d107214b0e96386dd2591494e2d487aea4a319441b0524b80ca5162924c89b107d248e2d285308bb3169c25a41518c2e0fe2071c373066d024e310840e80c747442ec9485124605d4049817900861f0c960806307c64b1c924922325664a8c08481bb0616107432188bb117e20ec435815103ee09d407192cd100a522401f8621257949260b8924e9247248c03794690125488629e92d0924705e4a4285d902e2474496392b3249e248c26192c092474a8ca6c830b292e4b022ecd2c71246474404982e9008605c4963948528661884208840f0b5a127c3e184f30bb139fe753814f1cfd1f0e03780988bb34b1c0bc92b302ea1764a6387c3244149162bd85e28f8750cc29194cd299e45d496185d713de1f0a2ecd2c702f24acc0ba85d924430bfc299857b0bc6491426d84c3177e488416792c4a48b2ee491182cf259d1766a198523299a17642e794c722eb19243c0947c8bb353540cd94330c421764a4487c3a866531c32488ed0f021b9c3e186890ed20e141965173857a046249ad41b2551024e8e892c722e6248c049940322e9024e96391731246024c8ba433580de4eda049d2c722e6248c0b88071066a24ac0bc809300be4af496492d1254624d49594093a4a249249259253248a18440308092926b18440494923926a01c449192bd08864b228b9d17323a1536e42a856ea2e752148b992c722eb4b04261917501f62fbaa6cd2b32592535e10892a2a587131426192c2a99314b49e4548580e2234a8b9d17323a1500e0388922a2e752140378071299218840b89489258e45d407d817502f245cca6386490f02500aa63d2b306664b0426192a3298e)))) (q (q (ReplayFast.packedGroup 6 0xadc0ae83532c5e516414b80d2a05b40bc816858ca0ab41540d0565983465514082565788e216642b756558ae215ecac2c71b2b0958be0ae83cf0659588e38a87b0aad70a74150809f2ad5558e1d4956305f5587e2d1818eac3b06d464d543797b60f5c1ea8f4b1a823a24846885110fa03741e883b70d7209f4a1b8dc0ac2f168405996118206209441393bb118a557c0d1560d80a21494ac755d58b625752b04c6a50f6955a609b8198aa6b02cc0c755238e16182aa69c5c90f921f141db86b32ad2068a8dfc749237d51661eb94d2a86f3a240f38f08895f012c13181e2893b1274257858ca4b31894b0a41a983520f5407952578b92245c0cf4197806a184c47f40d18092065c0689446821f043ca92510788ae51a2878c62904c2077a871c05128b1431e22f94e4a183195c40950b980de195ca9150a1a23247bc10991d4a12f473c8ea820b2231421632886c0a0ff1894a1b507d802222ba83dc3fd08d941ce4b489e701be2b62832c6c120c31d2cab348b38c3622ca82dc1710aad22ce02088b2a0b3010430d81cea09301d492f503b8042495a459c3f71166073a813c45b2c21405e373860aa023113cb08463f8ca21b12046c08d21590aae843820f214103de0259060811b43b4808907b011a03dc849820b20fd03de31f80f70d66023412c95bd00220e2c1c093fd055518fe046861d085a1924b188671200a1e04ade804f202d03de2c0838121e219f4b0e408d811a43c432693b70512008403c962304010236833843501ee41ec31f95bd0096420c0089073238e11548169051011a436a31fc61d0c9a19c483380f720f618fcb18902700fa24743a98360a04f10d4216858b0b0215e42c39065209118fe83f85810c9a161c31f807d123a0d840b285568c7f41ec10a9067086a03dc21690650c7e5104813463fa1b61874326907b01ee419c21a8215085a41948139535207641f482d903d20b21eec370863ea0fb10d4046902d20cb060412f9065019e01342568464a077419c21a864d01ee41ec30e8305123a204c1008011051256f484b908520fa416c871808d20ca40ea83ec61d20f6193418282010512204c00895bd212e42142c08587123a01e42aa867120ce10d407b858b06f20e042bc96310f021ecc400876d0bfe1aa412f9049a04e085481f907d011a4082813d049217202348135085a10a441c10a9631218d425e07b8581060a1934100828907021cc416c90f10c9a0c144098079123a1eec2c085870aaa41bc86d853d1fba131c828508b828a05ea841c0532b79405e2168379070e401417e82592a914046876842d2022404c87482132125404687690170c52096480896092b7a014c027802f009610b407b901320a2015c87490cf205a43d4b0b80f924b2587a80bd01720f710b48095017a02e43a2834c25f095a033a80bc21920fd4046216901321d2086c85e5009a0d2405c8048211202141ce12c86292c1a1ab2802d073200a40241049010a0cb06040c39064a0f3420c83d9016a0d341a48605073a0f208541079072a0f3422c1059078a10758bc84b820b210558be109821920e543068608213211541ee804820d200941a610d820f212d419e32694bea0cb097c06450618c52098c0ef442d82e205d4b17965502f216042c390bd20ca118422c855520ce436c0c3818500de06fc0168179215a41841bc83872ca60cd4216906905f243c482882cb098e29c2834d653085a018a833d093041242b4b29907ea0cb05e4b2a90bd0f8602640358071212641942c085870aaa05e41c38381065a0824856861d07160e040c19653291241ec81f82a51cfe4212832d067041241a4b299064acab05e4b2b96552179595e30e864d012e19cab2ac04520fe0824849562fa1d242b4b29907f042e58ba73fc275098e39fc6895653808a56f2b28c61d28f1593e0c281870c02180c016564d8c9e1b12adec2592b79545e3169516923f192c48f564b971602dc5db5649809a129c93142ab854a0aaab23c185030e06fc03e802cac8b010c0655643851e03ca07bc28701ed59061758532ac7f172c0d140f7830e060c03a80f6ac7b01ac9fe563b8b020e0440047cd80fa1f32b1cce4b16a958de0c09635830606da858d087042642c2b11c67d0ca60e041c3861d2c4620148fd8747066158ce3a58552ac631e14a284d6b8c86504a68bcd1701c235aab07c627008e1174b07562f82f242f2b16c0b32c57037c80e544b8cfa512a5c8cbed169a02dc5c8562996862dfc05b8b74ac4f1c1c3795623837e588ab12c16502f5588e30e83870b0e19f4402860b0f0e1e1437956218e0e1ecab0fc15120c158361bc83870c9a19c4aa4960d10261c54027835505f958763e4961b8c8e1b02b0cd0cf0876436a5c4c0b71711585e22390ce8123189c2528090ac2b19f48fd561387d20fac23456118c4e583e252840ea8bf1c4c3d9545b830a061ca2d4e378c9a19ca62ecb9118ba02cc71b4001886a000202cc05928bd58360c2818703be06f42f9802c919316bc1d688c8ac17196403e9522ac130bb40ee5607816e063ab02c3ef07d61552b01c4d50b2602dc0c7954f2be9580631386250a5d229644688a4abff1e84afec6830b1957ee0e081bf053557e611882a0abef0fa41f684b4abeb164cad055f38e1e1c7c30555f18bf217b439555ef88da11943258360abdb) (ReplayFast.packedGroup 6 0x682817c88910f2079c1a0971a863b33d4b938dee810f1fac55f96ad2d1641040438e2f0d220c7415b83d12d863a4c81786bd0fc63e0c3a696f5065e1e4433691faa05f1facb4590412d5a0c740438e2f0d225b0c749902f07a22afc3ce972d0e9a14a42bd85812da95b0e15b95c11ef60884489884d10f65c9c6a580d32c5e057435981e528b2035413c568d878e068a18ecabb157e3c44b6183d5063a1afc35e87e31f065bd4b4687190c1552960d78d4a863b3c44b6183d50f8e3c44b6183d5010e38bc348873101a6352c1e1972d294a3dec2e2814f034221344278913111a087c1b4831d03ca0ac414e56c3810e38bc3488e93055a08841e08913109a21eca9196c32a7a352ab61c3c101ba067413b831306164c8aa91c0871c5e1a447498221122621eca9186b304f65a4e0708f6aaa471a44749822112262134b9680d30e96352cb498f7a92270e9441688712ce60914b118ca501563d7c1d581352db1021e3ce96c31a96021c48996eb27ad244e15b95c11ef617141e88e9301ba0f1c0d1885110fa5cb43a6832f03ca09f435c8f6a810f5b0c6a58f1107865ccc1ea80870d661afc35e89131ed6172406f84e503462144a0784d1082a2aec55f96590fc602047c195230cda5bd430555238f1e4f1ca9149138d7a2aec55f96f12e59021eb9983d52d8610d404387c683db061415c93d2810f352c7b580df1e220f0c2e481a3109e2234272873107aa09c43ce8dcb2cb2021cae885810ba64f4c7bd82b3029e0c7418c81ed12255cce78896c31a963a4c7b580dd07861ae4846885110fa09f4b98c1e71b955c96345865d0dbd5b0e1d496c3056e40bcb9256f1ade246fab61d6c301a61afc55d8abf03060f5c3ce93d305761af430596f12e595bfe07596feae5f075409c82fead8754f41eb85d701a65c34788818307521e74b26867d045e0e4474983a91b960abc0f392e104ce0b8cb61572d8fc63e0ab95c2b703020eac09a879905f218b4b6881df0a52012cb8b5729909a21c43ff823f0566071417c572781ba0f1cb445711ac5e0574b88854eae4b0f443ce81832c5e05741c89459045a01d40785723abb65c864398844ae3f0354a2c571dace6324aae6d71d2b9a37c2b8ec34d06823cfab8dd56f06d209da794cc932a6a3ca2750cc752a6a3a8234ac695016a461a990d31d0f4a4c82b8cc0f128b15c5e2b88198ad03231cb4a55cd868636e2061c3ab0f3204d40cc82f901865732728cd092d023942b8ac0df11f15c4e33e82669013081c404971180ea5162b87c5ed28dd5c36405880900f206b26edcf291d425c246ed570b843e0e42b84c1e72e0f0d0496a5705870a0ddc1c594ceae07139408253c788d24f1c2355701870a0ddc17d56ff81d200b2b6ac2b7065e07ecb7f96fb2daa19b43c756ff8e321c2cb6ad6d5299d5bf672880df1a115bee15d86f2adf30bec17e804f03bd5bde3488e48adeb0aec3858940ade70ea41ea879d2dca46fc1c381bd05f552963a594a4ade31c64b4656ef857200b2b76c5d702b606b2b75c181036d5ba62eb96e2adcf1c643c556e587524f4c9f982bb0c155b8e0b681acad5b5ab4b4556e183ce4752b6fd08d078e56d2b6ec27706220672b6dc8c5104d5b662da8198ad2f1d74b4b56d7ad560044023836108d55b561d581b6ada70a74b6382a0ada30f543ce875d0eae533ab67c04d08d9533e9f994cf07215b361de80df2cb15b2e1de83b91a7153d602594f4a14303cc68c90a0ad830eecb605681877a5a02b64c07708d15b1e03a8812ad8b079c97096c38f4a4b8ab60c3b91d055afe0b99458ad7b0aec1c856bb81ba068ab51c14f0339333666695351f713aa62f885ed0ed135b61d496a29a3335b475480df1a315ae66ed9535189935b606e80e11ad95ade6d18ddb1bc637bc23880e109b2170426756b5a77a0f7ab59c04d08255ab63f596acad631bb430556af895a13fab56c7e306b23e0ab55c46d08c601c41b056a980de2402a49d53d2926034a9e3c3ff09fd07369e381ccad4f037c2e481a2ad4b54f4b2680d2ad47099cb50c2db07215a7e359969d8bae0f5c16c413f827e0662b4dc5292d331afc30556978eae182ab4ac4d92b41588e34a9622ad270374b445691816a040ab47c22f2a055a363c9878d0cda46fab45d6831e015a262e281a2ad0b16d4b4256878d7a540ab42c3af018e05dc0cc56838fd63b4ab40c0df034559fe1dd83b91d7a4f5c7a1567d8fce3ffaa73c04b29cd59ee0a796798b8a0682b3bc583096959d609e8534ace7168caf3567187fe18c2b37c3fd0a6959b6305966703f60cbab35c38504d959a6134826d04560abab33c7470ea2182ab11c0b50489580e09a83ab03310bce0c382f2aacb0f0cab250a9878e42a28f3c5b323cd57d61d19602ab830f44ae0557389aa57d23ccc3ab2ae51b963cc86e4a7c7085c9f1561f8746581aad2c3ad2c4554261d3961ea20f01c4883537d808254220f9c06903e5486e30e937c82a300fc0a84779874a56923b8c64d289d12be90d87710ef24d9a172c629095d043e172810ea1c718ac871564787d6591aaefc5b72bbd24ae03e892aa64b014c99251e78f36129424b91e7284156aead5823eac0f1684b0356658b425264b035663875a04f439082fcacc3173c1e887c8acbf0e5c1ef565d8b3a579aa9ac5a12a69596e38d8532a05f)) (q (ReplayFast.packedGroup 6 0x1c6c7f78e4b015606642b8880106fa0be412c8df32eae0804b834f3f826a0eacaee8f3f04c65c5ab08c7eb026a0eacb6c8fc71d7606bc6c380dd09de3d04b6083592da21c6c7f796110156040c725882510561b349dd8879114e09ec0ce827d06be5cdab08c3ab03324f3c2b89610ada32cc459687992e5e0e1415c93cf055e37ccbab80bd068200b496a807523c93cfe7a087992bba0df412c82d91be6572c79f5611ae362cc45968f41070a0dfc11782f9237e092416c8df32afe3cfebab970693735b041488f3f0e2a0eb44dc8f4319b63af4b088e69016256943d9868b2e465d62b08ccdb07321c549f48fc92a6a20b445183df29270d046fa49b99e7e0a44ad29493036d26d64dc89b5237e1f143c596fb0c8e182aa37c26301960bec012802706fa46fc3e44f3f85221fac80087eb19b23cfc73380b1036e3aec1cc946e9e7f1fac75d8cd907323cfc0558cd9036e51be069953d0d661d2c7fa8fe101c213942e08103104a209ca15882d099e158c0c74f3fad821fac66c839916622cb4b688f3f107e4eecbb080d32a7a5844327946eada31fac5988b2d06b25c6c0db961181a654f48df95cd845e19f49e74f3f823604f40c6859d1fdd376e15b818107565d9c1e6839127ae04d41a982f90f3218b48008b312da20cbc149972a85233cfc15b829106a604d41d582f90fd6376c2db819901ee568a79fcdeb052204d40d783ab0b6e0664b6580ab1e7e1fc47ef8fed89ca3a8279fc7f11b093a86b5380df27c1392e27785992c2115a607991e486234eec06e96dd0ad2068a148c7eb2ece0c4415b83531c960f346ed83ad2cc65d141488cdb1cd23fc41cc80b12cba58dc422839110e6087c122868b0d261ed47e4429186a60adc1d681b7079a060c0ae962f07220a44a2c4e4b86221facbb38deb1e7e0adc1d681b707a2060c069953d07221a14b26455ba89254d218ec31d1b450c463f5976706223a8419c8ddb11925734bae975307aa0ac446483ad06720e6472587b30e1e1c7c85693f30ab65b2c1ef87f1114639947f6882d2cb9392e2d98e4aac0b4f746e955cd8fd65d9c1888ea11bb65814ae68cdaac0b1fac1888ea11bb60eb4bb3960906725734b1b8eb0ab9b06dc1ea83ad0306034ca9e85d727a61afc35e82df05761ec43b486a102be5814b724ea1ab9a3a82725c0cf09fe3ec43f88e4b23015daea2496a69d431fac1888ea11bb62324bb5975d9e86336c7348ff107720e64bae576baea60f5446483ad036e034ca9e86bf2ed61754b74876905761c3c17e576b81aa1fc47328fed1fbe167427288f8aebb0f7c420965c8ab7034ca9e85d727ba156aba4d6ff2dd159fe1ea86bf053a195cb4e502f823604f40c6818b0b3a02c472c4ea1ab9a5d4c1d487eb2ece0c446f596092c6a3ac47508eb989fe3ec498b4eb187323f24b3f8e9c9d4358d41ea93d3057606dcba480d29d3b5264a9a4deb8fd6376a188c7eb2d820c4475083392ebe22846f58c931d3a336a6f5c3112d821fac75083392ebe228c4168ddb119237ac734965d1fe13a86b608ddb1d623a84ba94eb18fe23ae2750c3ad1d42211443987f11cca02c4aed868b0d261ed47e24ea191923a8475883431cca59747f64eb19c3a597479c4ea187325d7c45087f12ed53a7663a902f189937aeb6083392ebe229c41588a3105a0e646f58da31d42380c058965d03163ac408d976d1d3a13ccaf54debad820ce4baf88a3105a37acbacc5b30b5e5d726f5c3992d820ce4baf88a310e220b445083ad1bd640bc70e80b12cba569cbac8f38a05f5b0481781b69bd70eb46cb80b10442597412297591bd540be43c81e702e6516406a902eaeb31a2cbac576b82fa3994b2e95e704423fb42b2976b11295db6390966eaed70accb31480987ae175cabf88092d390c463f5976706223cfe3f88ffe86230ea43f583110672376cb048f3f2ea50c4618897538fe2335ab86c0b327693cfe1cc96c107be228c41687f12ea5376e3f88ffc86230e64b6087eb2b9a0abc1ef81b71142228c06985d707ae20b4b8695351bb64b543f883112eae3cfaad7c4e502050c46ae682af0bae060c1cc817d0b664fa49ee8721062202ac0c7859d1d623fb479c8deb03ce199496a955326350c4635282af214621e41d496c104d609a410f81d5112a5dac06a83111d0656bc798576b87ae5bb4a2c815524b50c46ae181a725aa0c44932576986fe09b2bb3c79d0f364002bb2d63527ad5d8e45093bb2d4d5d866c396a71fc15d7e1ef965f07323182baec399199a54d4b2e8e48aeb70e64a9a57598e421edababcdf303ce3aeabaac59d031d40be13e902f0d661cc4b4e575399ae54d47e25751877a5a9aba7c8df0ab139460b184250ab1342645093bb2d4e3f8a425cd0910963942b61c13d05725b0aba6c17128b206daba5c1c32ddd5d06ba081b6ab2315c4ac85749aa7a1afc14785d50ed15d1e3ce9745ac6e4f5aba1c7d51d795d060c183cf02ba0cc4b33973f8f4208bc1c8573d8752075c38c82faadbb05fc9dd88792dba2252b5dc5cb2d7552e60ad94b8ae7701ac04c573990fa09f2b6cc0c72db15cde18583deae6b05d417f57338e160bf2b8ec3a907220be40ea925aae37075c38c82fea7c34f8442856f1901e21d2b75ce032ce631d2b6ad71d1c395b0e0aa957aad17022426f9658a77b1f9c75c51fba77a) (q (ReplayFast.packedGroup 6 0xf5cb8ec7d71f0d5c0e3cd83a91ada099c2bc82ed0f6d24263cd83a90b6e577cad182ef05be24240cc42f387520b6c1795121a242083489556dd8826546c0268264ad5b0ea40ea96dcacff194c3615617a5aa09d498f55db87521c7c35087b0ab870ea438a95a50d421a6c12c82fb05761e4c30586490f1954862779616a183156403790c0843b0e9ca9a413f827e0874436c3d5208113a606f8f6a843b0b0cba296ad052204fca908dcb07ae06dc148813f2a425d1416180871ea23a4c1e88f1103ce5dec1eb8d4b01ba0df41d492d7026a3d7c17c84e9038a0414414886d0cce0872a91c3a727a154861488f870fa25d129f1c50f0e8a1c2cb7d53d78ba65742971c0d3051e5afa96bc3a9026a5b6209fc13f05224b5c788974720814b5e14892d71a96372cba282c307864b8a96bc13f05225d14820972d15762afc96b52e3a5c62144415977b1ed64f0e06f9702a5c75a9c7b552d78f3a576a940c18304561e74b3f93d72a425b1c03c9458a44f0adc196413f827e46c6ba282c32d59421e1f9936ca02f24c43d342f384a20e4209fc2af052204fc0fece9315762afc1d48dcb2ec2421c15b908b1a9606dc06e8181026a1e64b9f82f903ae0bcc03c81fd202e0cc2179c54f0c9a5e14179977ea1170adc74981e5211601d403c945906623dac7c3873107924f0a845c2b70a9e195c0ae8330a10f3a4c6e582012b861934b49977e827f0a44157813f1e22057e15b832d157e372c0b8977d2ece06dc0b0815703025c7209fc2911d260abc1d48dcb03ce057c6a581b701ba04d48ea96d9244e04fc039806b2116495209fd08721120ea48d892810722099409f82e31ee6546c971851925ad057e1488dcb1d26079c15792d5068a3e0c84383c115762afc1d4815f0e624f8cb9f973d237e5d720afd2e52a7a0c3c7c392550e7a057c7bd53e38522372cba293e30f02192497187a525c21874339952320814f8e96a92df27c60b8c3c95787a232458c07f91eaaeff4464bbf91e4af0b403c852821b21655d86b54806f056e5d82bc1d119221a03ec89c57818e4a0beabbfc21b23dd5df6bbe90a485e70bcc076577da112083c80745699a3215a2a50c64905b1472e1d482ff05fa0754b7749019d26528448095c31e2201e41ac8f832d363dec39b977d1a9603740a791caaefb3a4c78883c103ca2024baed75d1f0d5dee04480871ea15de632b80750a9d5dde19594df28b15dd633891c90c921f1abb9c4610ced5dc6289858caedf1b343d3576d8e621e32bb3c2b72c5d5d961708390aec3153c32b817106615d769e18f6aaeb31f3c7c153c38d76171cb0893c30f795d5e15b874d065d5d4e28995feae9313947b5574585223e12ba0c7310f795ce606e96bb0d6e5ce44285737a15a4f5ab8ec3a907225c7409c925aae5755fcae587c6a9ab01bca6a572380de204ab8bd183227603e48f65707886a19a259ac3d516695bce3a6953cacd759ac79856e5828a5162b6ec0c104c9584635d9610ada3034c359827a827f16c409f569bab960d4448080790ab159ae07084df02095846070827c9fc70adcb9e93d70f3e3f8a817c11b205d57ae06f85c92cb156d6bab8f40a927034cb7486b301aa09eaa3dc75f05b151be35b95b4963b04d41d68b1ca05f02ac0c54fef87323a727f1c2b727ae0f343d0966c85231f7c1484f3f9f4a57ac26f8fe09d631c6c09e82fe9d4359747f74ddb8c9e1db2576c3a92cd60be24dac08102f50c463ed8ffc85230a441888ddb0e2a2bb4aef8715136a39a466d80b1075a56943d9868b0b1e16ccbac8fc9108a231cb4a8fe295db376c1d682910e2a0d645768135163b16dcaee819904c61eda576c2910622376c4da87eb2ece336c57697651e852bb638a93e9075a1ecc2bc94931d6126d61d6871506b256943d985710b6657444da947b0f2526d638a83ad0f6616cc2b895d109fe0f543e4874b0d7a1afc2c785732b4a577c46483592e5e1a84a3796f3136a2c745938aed161205f41cc84e50a0e02cca9a84710b8240ac9244ddb86220a441ac87eb20020f5475082b71bb61d34198815d036d3a863f58f41077240bc1d581352c22399c79f8fe109ca06bc7508d86ac2340bc09a83ab0fd63d041dc900106225b640d78fc71b0e3f84b5380df08e213642e488511056503c08184cf01561acc0cc85712ba140be3f58f4107720c44800829119b20e64b08902f11460f7c1a08df2a05f399c0588b31165a0d644168871205e54d4b2e95e71f8e3fbc2c7871b2caa14d429982ff0c5e142c0e28243047e1a2c10f9687237e5a6ab31c6bf0a5158463f5831120022cc459682912ece06dcaedc3d503da0d64aed87192e365cbcba455db87aa060c725c0d3166b1afc35e96e486230a441ac87eb06220adc7258715075a598c3cc82fd05f6046c0de9611166a336c75e8ff1073216740c6884510e656943d9868b0c5216cc7e480b32bb65d0473456118e9a50043d94e4ba0023aec1e895c10e9a0eec7fa8331065e05740f28d8701ba5c9c428887d04fa26e6359872e86230a444dc831110df1c54aef4311937204d41d596c105221fac8008f411d76392c733839704423cfc0d78d8701ba0c44412886f02061b6cad34f3f815602d40cc85b51f8d392e3f58ebb1e8204d41d596c106b25b64b8d8fc7035e361c06e96110d161a9c2fb867d1e7e) (ReplayFast.packedGroup 6 0x38bc7888d4b0dea59f417c83a502fe0f0c34886a9038a42d498e8391043e244c12095b7109a21cc183892d199a0682baac41726ad21b64368778818716d40615747ab060c52824c2a120920a72ba1c0ef2bf55cde17c967d03bd5b8e035925eaad718a4354493185223e14b968779036e24c41e982b702ba0cc43a6904092630a4409f8e2f194a02c43bc81b707a624c4ab597432dc60ddcb9b57438ef20f4c1c29737a0825ca6b7695f8ae3b1cf43de56e38306588c17e857f2dc555ae09f82911c5e3e142d180d52ad524c609f82911c5e3e146529673109224c42d183a50dea1a443d3566d856e1c64385966ca3c31e848f0570b8b5a0ff429756f981be13949f09702a5ff5be497f4079abf201e414d570387865a9ab5ec79f2d795be6024804b05fd57e6b7c82a0a5ff4bfc064801b046257e4b7cc29b0ca6204ab56c3ad2b3d4ef66f5972d1f0933ce2d68cf2a2f73aec9de8e92997f32fc63080b31c9108de3ea8ca48147028c11b4311a2f60c4244fd3f3113d5a46bc1978701f203f48c0489f8b6e0604ad181fd0cfa034a3bcc89f027e1de414881af06a65a42b1ac5b30f6a1a640fe4cbf816232fa188d00106223e128bdd17b2c695a4e73487d51c5d5a467498e2f1a963c446e5822101ba0f1c0f3827710fe214c8468f6aaa5314442c649b5acfa54a417c4779913e0eac0c087790f3a26d42db95a32d220f5c06993f30cfa07f2b48c291027e3a4c7178d4b0442037494d8f6aac0716dcb0149b5852226d2ad8c3d12b6159f617c862d05f926d644f81af1d26227c6a583c701ba04fc7178f850d2208841618135010e244c7a88827109a13cc0ce8105028a26d23bcd67d0ef20a4444f95df0e2a1f5c7c1567d85223e1a3bcc779035e227ab1ad67d1f0d50b61e480e10d76171c26c84712aa145ee3ea97588ef304fc44f942d22f658d43bc96910522352ab48c17f04420a443cc8f851f0e0acc3ca83a506e25aea3bcc6f50ef158d67178e670faa39a23bcc89f075604fc14881351f0a3a4c7178f870f2a0e9411083c90ef23d7c2da81af0332352c055817f2e525aeaae1c221253555e63bb91f8aa5f1364b48546f81ba51baa50c59f0d1e1e9aa37d46f2d750dc64298370a67b0bec31496f8999b157c3d3489f999a570a2b6c2452a5e21d42b6889f09253336a16933d075a55e446487b10f661a2c2d98ccd2941588eb859622999b0e8c0588221199a4feeb908244a67b4cf4ae141f18c524fea0f7c1f103de5662b11c3a305f60bf40e2811b2502062aabcd5792b870a446525579a67a55e4a504fff9ffe58d2abcc2911d261c847b9859d2d2655aeba488f8a94304fc1488e2ea85b0a447494ea1ace63a829f7ce932e863aea99ec13f05860a447c28e931c5e168c0438f512d2623e426f8f6a8ef30e943bc93ef2c454a6e35c96de999b0e8cb2e8ccc8ff71fec0475281ae4208fa8e5c21725bd405e4249016a33744648f28215239d45ee1e383c91b1144ce73380b119b144b666d80b11cd1447e896911f042e44ca423c17d108d448642288730485443e42280b1044221cc11f50bb9056041a7ffc7f10fbe3ffa845c5d727b924064158900a0ab191ca504e4b89b203840814b1d8e6e141c484c5c520a92406b4981028ee34ecc083466587325d5209fc291027d057e0af92af2af244f216fc0d50205057e890821304324a6a09fc9011b96057c09f83a906b205dc48482df0d4a096412f942d1ebe13bc7c1866502f2329405984ff2336443c9638771041645ea16fc3591f0604fc3cd83a9163a06042db87b705be392c9e94b1d827e1e6c1d481b703060f4c9e982df0f6124261ac8f83163a06dc0c089091c970f54b8e4b1d84560f4c7b5970309ca1a9427f933492030abc0af8dcb1d260d4c78881e712024b7228bc3c32cb1057e0af813f0f360a4499e8517056e4a040db81832c5e4f4c8454517827e057c148933d1b960ea4788956b1c9616dc0d792d7026a2c746a58f5f03321c54390871f02fe0f0c27780c11f063dcc20983450b323dac27f85c92d4e11c491890bb26a6213428b88989c970a4409f879b03da08ac55d8abf075206dc725972f2dfe570cb1a96e92dda0bfc8e5825904ae02a42ba87b6ab870a4455d8abf2b8604fa725c13f0f36060c55f87150e3e392cb1ad71d1f0555ae157815ea67b0df494081b707a60aba940c3a90b6e04d40cc825705f1098e035806f0535057e0af813f0f365cdc13147a982c2566a131c29115762afc0af813f0f36098c0f6822b267a3e0c3d48b1d2e5e06dcb7f829b25025c723d4c291027e057c131933d1f062aec55f879b03da08ac1d4871f0f5206042db81352d5a0664ab58b352e391ea655d822b027e1e6c1d481b72c6a4f4c17182670d361ea40fe971ca67b3c4455d8abf0f3607b4115871527d22c74b978f5f036e5bfc277818305420a6c2ea93d32502194c7bd82bb09fe3e1c3b6873d2679098e0af813f07520df41e9826283fb1e6ca9e80d30bae193cb02415fae8e04fc1488dcb1d2607f40af8f1103ce4b541a28f830e2a4fa47af84ef09fe4b6aba3c37d027e0ea4ba383cf04c706dc2db813503320be413195a2ae8f04fcaed837d0522372c7498f1103ce5d1cbae87151f0619941a2931b285e4b52baec3a92c123d7caef82fb194a098c0599182ae8f568cad281b71f06))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba4a2c81451086087448985370772221645288a88a6f2afc55d8f5f1ee646fc20387170a6d210e39882b5107e210c444888511522afc55d91bf1de23dcc38b87930c4214d2778c1232b913b1638b870901d13a8611b81b71d420c4275dc7eb19493a860439603277a0ed4820953d01a61d0c3f58abf15763dac07484e5262e13fc28086a30cda4c7436b931a85ab220c16a4e778c3e1cb2701c0872d050c4611b8393010e06dcb0183111e023aec7a095b51f0a0f0415a83df114221e4444956f0e623f84070961104fa5a7c80048a5914a0f7a188c237036e0e4c1b982af0621336638b87928623021c66c83111bd71fac7884311ac060ad418886f52d864b540f393ef1d2645eca9e96c107be1e04451931b1106083416a4cd9ac063b1473b962303ce5cac96a492dae06378a489c39f0b3a048c0c64735a2fa1ca495444ab878659ea153c0df1de108deb4c82a7010e1cd40db9603046e33647a08f8507320ee41ef88a3114e20b441595351f8e12ac73391331d42062c08d966f1e7d12ae0438f850956055448944ab84563e145988b2d07a6060c0439603214a0e447f090410bae034ca9e8deb0d7a1bbc8df84e505821a8c98b811709564fb211bc0872c0606dc39a82a7125a380c0aa932b010e5a4c0e3823701623ca43d28f389c074c84ad98e032d0524b604381b70e6a0a9c8c9904102ab0f4c49680d32a7a0a3c377945902aa0b0295cc7df1949464e11583d30306021cb0190a526424ef49f983912082034ca9e86bd0e860b040158015003a46fcafc86a30c52499c1324ffd8c921db279cd1930e524ae2794c0b1224259ca741d6f91de11cd61538087036e580c7418f011d7633647a08f85056a0f041cc83df11422224ab787312a7a400439a878d1ff93a0e0439603054e4f7c7628e8319263c441d096c107be228c453882d10563ca49e8811b02463ce4b378f1d011259aa9efc087036e0a9c1578310a657021cb114e1d80a653ba188d603108e079c96a95cb04021934404878b0621211e3f58e9285a7210c44282d28e0b053c2e283192b0606821d2c01505810a9e37a932b054e365c6f983a518990a9e99586f5054e38747a083a519250a9e043932b2a5a0a9c37a81b72c061c147808e671f0a0ad40e3839d07720f7c9ef82d48e0b021cb0186f50e0a380cbae823707420ad442396929c074aa40e387eb1c5d211e0e395bf2ce51c160438f01190a383c1d2c0b10d221c12153d32b0dea021c1d282a72c065b0c96a95b5108e5b54788882d2d82228cbaf4847810e079c73b82b51c050e960438dad1b2e368c6f98db9189a0ad411083a52ce60f043ca88469c070e8470196eb038e56feadf8842a657021c0db932b2ece021cbbd8dad1b72372c19d9718aef7021cb0197192ecf5d7482057618c3e1c9abaec3d3125a175c069952502260a3c0d6571987a608ac0c18703214a18941c886eb021e549408b81130e5a005400e94ff2bf205ec13280990186499a995c2af26555b0eae582010c9a17e42f687910e4d08de11b8cdaac473c0c3ea8ed2a65706dcb11932b2d33372ca80c7eb1be54cae043960320825caca9e92d52b6a4cac3c0931b0426083489b95012551588e0db83d72081580eb018ec5068e3c42b01c33d06823b4a97fd40705ad405e011801d2e311de638b860a8e0b168c1d390172a111c0e1358267009653fa2f2c025002e032a148c57d096d069e2d984fe828338bc0588ca4827f1c142f2870281d31af4b4c4087852204fc04383ad01d206bcb01814103273c440558ccd1a95050615b8353032503a61488ca5157e04fc7178779036e0f4c04383ad0f36060c9f981a706b205cc7c18f6b09ca1f5c7c3945901aa03a407588f90b3a16847b98f5f0e425b0c0a0802c834f04fc1488e2f194a02c455f8779036e0f4c04383ad0f36060c9f982b1034e04fc1488779010e3c441588dcb1c5e329405881b707a60eb43cd818327e64bfc7c1834522fa033c3eb96351f0d4bfe1e983ad0e2a1ecc97f85b31369069e15b81a723c257ccb11575989fe3ec40679745997e4602233d25f00ee01ac233533d875a4cf43db5737a406466407c914c834f0adc0fd9227065e069c327829e961303bc01691e513fe037c584516da2f20c2c8b641ab83564f74b7f49b589fe3ec48c04193832626d2b96c01b00220332b1fc5cb07960682a3fc0430f854df61e5963e8a6f16b425e85830a6d3e6627284f31f314cae6f5972ca36310d49be4ccdadf23daa498c5f90ce124b60c1879d28fe034a489c7df200121b6211846a8f330ee41ef4695819a0662043c13f0562021a322c61d2ee90c1e311861f05fd021e8d8808685c7172406f84e50a2d090606f8fde83e317fc2fb876881870ff43224087ae8a0a4449880870ef204fc71783ab079a060415b91e1026a59f417c80c32e6e1abc7af804b0d29021eba2824110da24c43bc813f05860a440d78e2f0d220b8caee9041010e3d44279830703e2244a183cf51070a4f5c14e8f7b12563dac280841726550b8e09f82911c5e1a441d282b9070a0acc3ca877905860b8c82080871ea213cc3cc86bd060e244e28093388f333c446a583c302fe4f5c150829d1ef6035403a814f033a05ac923884d10a21ffc415823b02050c1e31286a884831de449883ab10da06048f08795027e0a440d78799026a) (ReplayFast.packedGroup 6 0x3dcc83a81af1a960f2c4da96031e224aa415a817302ee1e1c3c195b7248e487c95792b1044608940a3814d024a197c33087392b3126d60d78d4b076616dc7178abb157e26d41ab90a5015602d40cc8f5f02da324a852c3cb20873fb47b549b59c5e3a4c110888b294905067ff808710ea04140439043056238bc0a089b5038e31d40ee92ac9927324c3da81fb06653f1e15a94b69bdf097c0cc4da38e8a143c2a94c4d87e64d4a516c65523ad28a6110839d0ffd1aee35d909e862f0e843d3423fade209120a5c14b1f8e1a4c733414b8d1e5bda082cdcb020a33d41de8c4d073208fc6f196a7109a20b4b5c92b92a0104166e58df11b464f446f184e51b9631341cc8a29010e36b451683d504e2034ca9e96f305461acc3988db91bde0ee415a833b0b8222141ef81450296228445394592856222441580d509a20c5c0828103006202b4852455b8ab65a9a7f0c3b12c41361e1ca96cb1fc2361c6f596a728bf0cecb5a53b9804a007cba14b2da7e60ec45964b3196624ee47a0c3b10721368e0db823f1b460ec4b4c4da39b96368c1dd8c4d010e36b41cf93d1047e1fac6f996092d7220b47a088a328f636e2442c33b11093f7e2d684bd28be12ea7e2c62b0e553d061cc83bb105a228c1ef8349108a20acb798fc501663f7a6f5cdeb1e8155be132867d29df18a435354b7873e52daa62c62b292952de82e891281db009400f80eca9631a6c350969683fb0f5c3ce818327e607f4a10549380460074078547b86760f7aa37d6f32779517e1fe850083fb1a6c0fe4fdf9c963f7a97bd2f70a65511e32786e70d8a501e2f78726a7df1d7ca1a53df873e244ca038ef0a7a337d43ef8dcaa7970afc197426f8f2209bc3c953b98c0a00ac160532b8046005406553218a1614ca97fc5c32e394ae61d89608908321044894901810e32947698f5f073e02cca9a84ef12022112915c7530f2145ee2d7945ea13f11c426c84cea0bb048c97f5025857a0cc211fc23f1b2d3fc61f190a49e8713942644f3f87720efc7a14f318d265a04422423f847e06da163d3bb1e7d08fe62680b11b96021c6d6823f07a60ac47988db907720cecb2f88a3114e0b1c415821f1bc613943ef81031bea0354b944f319b961f7c6fa96f31be31fc46f84f2991420cec7944e83810e3a0c6934d399a723fb47984ccd9a9633347884c758b6631d2732ce650f7926d606789b485930b247694eff9fda23e408183630ac62094413942b10e2133c366824489d313a46a54ebd8e261e32732c6b30549335e069828f02ba5162407c6f5101d324e3a887b4925b4eec4964c858b425a5211fc23f036d31d634f87110f5d225e1e8947a8f6b16cc3da87b30d321a7ca5b488b878e51ba16bc1230df60b5a43fc64b0c1508fe11f8d9690f71fc473242c58e261e4a13bc7130f5d08fe04382ad058a08fc6428c75194a08841dd887b2cbe09dc45096bf10f20354b68487b86920cec66b96f3192509de65283bb0442021c642839d213e428cb2f88a1114621e444a82b519260574b8f8276847f021c11f8dac901f1a2c3d742c98fe23bfa11fcda3058a08fcb5f80d505920eec6e542c98672088405883a3058e209c451810307be5d22163c0b1105a45ec2b295e6847f0b14156823f2d3109ee00880f0847f088405883a30306034c359823f07760f0455d8f11058e54d47af963506ea0574b17945903ca035413c887b10fe21c4407827a858f08fc1dd83c11e22088405883a3108a20ac439827b848a1b6c0ae971f020508fea9e873101a61acc11080b1074605f411f95e7031615948bd887b1116228c13d80d528b205140ae82c707be4f2c788423f84420f5c41f884510f221cca49823f20ba0b2c16490a311290b1604382c510eb3b4c3ef8f02858b5a64162889710ea466c11080b106723fc4af3856522f63af27f8d19b067220b475ec8a32cbe372a162c2c5112f4ae466d42c5858a21d674987df1d790b16058817d055a08848cd93210b6621d444b922b204a0b148be4897a3360884058817d073a5974af3818b0abe15948bd893711463fc499582c785960b1c44b823ea657466cb2f8f871ffe1adc3de87132ed948ae058817d073a021c422882d10e6228c122823f0d161ebc7ff87132656417409182cb2cbe3dca82ed22b20ba0b12995c0492962511a990d19b044202c40be839d019e40948be82c52a6a3d7c3ef8fc8858b0e74162519b87760f247c34875844202c41ce85b30f6a1ecc345824510ea4ee4b2e8ff10e263ffa7f8cff10fbe3dca8c9d5a72e42581a8bdc3a302fa20b443887ff031644ce164823ea14b01a4a6281f29e7f2284b2f43a58dde0e9213bc221077609dc3ff81e5056658ba79cc28f05593ca61dc965e81470a5405142c5907e211444a887306d20b1411f4ebb84564fb4750c2670096380e31181e091531c2493048a58f3a1d3439787c9050616041c882bf01d21e3430f879084fb09f48cd48438d223ca229bc219263509f6aa4977e84f309f41b1827886331d4c0b288cd0f9a1562188c74d0e5e0cbc198865302c2153a11bd699046e0e4c0438311036e580c29b8f011e823e1415a83b907be22844449319208254f40698731051e5b9418c45379bd63aec11b8311010e580c7508e03010e0ed412e837b06f20dd41b9824b036e0e4c9de90412a7a034c398828f0d7a)) (q (ReplayFast.packedGroup 6 0xac413e8d972c06378c3ce80eb03024fcc6f886bd0d7e38bc78182a71cce0a543c64e2f834e03ac092879d0e621efc6c28d87022637ac3f58d4b12023b4a6f8c2a30f3a1f1c98f87310e921d0c36686d113fe5b4c98e931b0c3a5c126f1cd972c0603cc68c972b0ad205e484b95491e21365e6e58cf51b5a365c6dc8de32d960cec163970284fb09f42a782b1277a0b240a0887b2559324e74982c88a9f37c46e5427d834e03ac092874d0e5e500471781a705620d5c092874d1e060a9ca00872f01d609f42a78e66854f13a415396fd068e324a781d52d2a921e2a733c2b123d9153e14b833302c205b492f819884fb0d5c092874d0562069c0798d19121a1e4413e866b012a05c42a783329c5f0d5c6e58cf5145e378c1de8fed0fd602ac6f981992bbe568c383816d24b20cca140c79d01e6590c140831b24ee1f1a6fac61d0c4a1e2a6c2c1811b090a5618d82952a4d090627487f1048137beb5791ea9b0b16dcb024d27826e0e9265fc6bf0ed10a9e1538d26848309046c247278c5a1c9a593d3590ef64e52549d2d923f1293671787eb1ccd24362808f9923d51a560c083b30b6e577c38893f30f6a533c486810f0046005434a49ff93fe293455f8a93164e29e41de814f073a2212423d207108e47da596c1050721227e0a787eb1a95211e18691da874b0ebc2db8def2b450c9e90a86d7242d0c7e36886cd24250b56b018db91b5a0cec6e542379bd656d442387eb2e6107661eb81810f3a0ecc44f414b8d5a052c27f8fb12671069e0d780ea82ab524c48641139ef61fac7fa4105864e044a075c1b7020a055404381a7024a1e740c1953d01a60f5c32780eb2eee4ef43d183b1165a0b5411b835b063e2cc43ab973f074a00640ec860a846f1e741eb81830f462cb41d8953d01a65ddc11b960325aa32fc98d42d5aeea201416a4cbf841a084c9549137008a0e9211bd2b90762034ca9e815d2c5e51641c28cbf04ce201411b4cbf87620e9400c804b296209aa1d2d4ff03c218a43d8423782be0994021926681d70494069953d0c9e0f5c0c1810502aa021c0d3879d2de6580c65f80eb0f460ec466d8b2d074a4c643c28b3081d7049408280d32a7a193cb798cbf010e0f5c1518155046e5afc3c28b31037a05e46fa86bd01d60d847818f852c264f1c8df4f859f4a1fac7a84df5ac9a17bc0f0827b802609ea598c17902bd1bae9dc822b0f461e7413382650d161a8434d9049011a1afc1c88b310c161bbc37587c90ae21eca1d2c3a51bea46fa79fcf3f27da18a40f08f83802600440774f3f8096497c0f0801d0be20b02788d72b21413c0e044913a9cd35cfcb2643a58bde5cfc1d281e082ab04940aa8e69055d3c069ee96b10b1905560aa81b69d270d1c1a58f8299af0f1c06e952082ab069c09282af19ae0552734d2e3036d37d600c81e09b1314c43964d87810e3c046c38f849a1337ac6668e830fd6361a0aac087046e0ec40aa4cdb8d421c443d84c93838e4aa21dad6ff2c99069e0db8105010e069cb0182b1076a0494a9e80d30c9e32fc649835b25aa0b2443d8cda9927041404393190f0a05e40af872903ba31d46494cdba55255240ed80452636084c89b4cbf87ae204cb6396ec834f069c0db4ca5aa5a56cc3d7487b838e21ec7174ab98162202e1de8fec834f04941e8908f020a0ac404383b52a7a034cb79875d10165afc1918179194a17bcb2680eb06c2069c0af93c72b661ca49928f990a0212e4ba241a78c3e201455c81a70f5d32960ee977502bd324e65f9179221a084c8c24ab98cee5184bba480b824a54f43ae80d307a20ed4405887506ea0574b88962f052e516243ac1830f3a4fccb1a480b85625d62382c3c3067a0ad43824113822624321dac1b7020a021c09283d701a654f40c182b10f3a2ae411b96bf02f20d6c3c2880b0146057c43a83b4957351bc09243b5876a49da486c6ef0581240615a888387861c1243ac01503b51aee2e380e10d75210e1cf859d2ab1203e2d7852e8cc31c6ca824125810e04947818df50cc236247c38395077a0d1c68483de8e6b0ebcb6c4661835e021c0928f031bea3e1c1a383950e6a060c66d90410f364ae41d88fc909de54d40598845105a20ac451810707be02047ff83b71e7e45ec0ae835709fe05ec98b8661231d1cd60d78087024a3c0c6fa8e69038e44b466d884320023e1c15883471ffe203c79f83570e69203e66d912d010e3c0c734839d2ebe59944518fc910e2220c2d98243101e56aa092c087024a21d23ecc90d03ed1dc605987712a690b5630f87b0824b1f7c0928dcb1ffe410495c83b11ebe13bc48085b72bbe0b5411581af1a960f2c2e587d9157202ac82147d99a962aec55f95df0e22568c34d85b71fc2182c1d892b904be06640bb90e302ea13a4b2c80891ea219ac3ec846895730664a8f8264911708348a742d58dea3d7c2778dcb1d26466c0d78d4b0b96222cb5d80dd2e720d7c1b4884d2cb2082c10782d49203049495c8f5f09de0ec48bd8f73194a05f41cf953501662114424882b0206035448081b70f2e0f4c2ea8f7b0b86141cb2b8f6a936b0f1497f490192023a4a1e4c3c92d7519861258049057a050a32fc90f213d04963ef8124828354b4ad987b0824b3ffc043887502821e5c0438ab9157a372c1588e2f2082071c1ce83b32bbe568c8bd952d0d16) (q (ReplayFast.packedGroup 6 0x82c9764125824a3092909c92b0ea62472903d1d723ee08548dd51f78f4a4b3a8ebc7a526cd470e3d29310a37b4b2c10a9362a37745543d29158a337486409f5193a82217728b6c5a72872178a8a7c5a52781450eb0086a70f42515a89cd52328920682896c2b706a65412893c5970fe62d2a891c3d50f8d4486325842aa23f1a64a8150a58bb6526a850c0e7253541d61cf818ca0870d54bab41978432065a66dc3b119b540061e196a29f9308ccb434fb1a28e110c8a94f9985f6532417c4f878746063a7c2c16528e13ac61ac8eb09be718846f94f7b8c56104a7b5c0dd2d193cfe00d801101913c4632c860a945f12cc5174f038656154a344c21904164c1211ac2350d113b4e99f913b04364c6275dc71903ae18c26f8cdef228e37c48a94eb9875a1eda066c023002a0332749c5b70f6d3a0e286816a9ccf111c9b64e2f8b2e23e26fad51504ae12e26f9c04d082137be6f7937108764e126f8c439229537be220844726d537ae2c985911eb5378e98c913b042a4ab26e5c165244d36e689c820f25b536b630f862305f5365e31084109b1316542c88f769b0f32ac7b280b317d5361693a936906264ba26a5c3a32cc934e61d695f30f6d349e95692dd041644ea15cc2b907120aecbb84d1996ba2d04b0f8b649a1302cc6174cf589562aca666c6292a81324e17f82fd0752077a61ac50f0eaa155a596cf1509563dfa584c82d2c3d29e69bf938f08824532526c627081528be31396b2925b01c4486c0450131229641a81a0913f02d40588c3491130114b9d42e785ce5a8243dc79d056e4b12425cea928511efe3df88751096083410c911e90eb1efc10d8211223d212e891821325391efe3df884b0412085488f484ba5d6082c8a147bfa56a4a9410791268f171e2c3df820d043244c23dfd12504264a8a3c5d2c922a6082c98547798c561c92394c72925aa4b7c10d912a8e531ca489e8211226d1ca6109820f26351c0e15c812f02311bae8b6917c8d2b02cc62d464589562f1a2b4c5950b263d8a2a7c3ab030213a69f996ef07210e960de81c3074901ce039806b02f50e9630385f52f010c768c1823d25590c4696e830b24d90b962dd853e85ab244c164d44909550a9e00e80110285044e1e3817f02250a5e3848778852b0f5c43a42778b5e09da140c0b70d264484b0f4241816e1a4c8c9423783062cb40d641a7abbe5674ad141958c4a1aaa0c9c5af092a1eca0a5c12305a6244a0a0c6fb296d044e9dd8889112a0674139831481d7021c0d380eb024a05041b983d107aa0abc16a856901e634641ad81130b6e577cad1878723de346407982af02ee1b746f781988227069c092814107aa0f4415782d50ad203cc68c8173237608dc089969b23a905060a0814b032a580c140819306b60a9a0c9c1a70296065414080eb02820ebc09282a303265a140bb817902e63ec427f926b022616dcaef95a303321e1c07b86eb1e21044e6f58113113e361a0c9c281034e052c0ca960301d605041d78181024a1e742b4822b0722064c37585b72bbe568c172951f0331064e11580eb075e069c1208d871e7e1fac0c982648503069c0a581952c0603ac0a083af030204943ce82af050208ac1c8829504820a8c9de4241834e03ac12096851f6213fc0b98deb0226361c3f58d4b09d2053c8e14295abbe043c1d24241834e03ac1d78deb0226361c3f58d4b1ed613a40a784e5237a47dc0b696d909fd06560a580eb02820ebc0d38125032a0a5464982a72d0a05dc7d884ff277a09048f585b72b4603cc0cc86450456412407b829716610a9e9de92b91d710a561ab81250e5e1d340ca81a702961e74075818102820ebc9f98295045609f41c882bd057e0a9c6fa80e9004e006455f8a79068e2c22153c22b1d761c0c3c54295824a1cbc3a680eb02820ebc0d380f31a320c444868791070a19ac3c6944d0e0506560758141075e0604092879d055e08ac1c882bf032a4ef4aef95a30d42349c3954195824a03ac0a082af0e9a1cbc1448195074a05dc0b68332832b0d5c15781250e5e0a24ad8857b0e9a50043ce80eb030205041d7822b07220afc9f98333114a05b41f485f31b121e320a5c141034e03ac0928dcb19ea36b41ca83bd029636e419d83df125a22820a5cdcb145e1e740c083af27e6423c0a5831d0fd621446f9940f2b464ae4a58880d0d665ada0a5cdcb145e1e749f9822b0a9e0e443f5872f057e37cc66d80e8828303ac0a083b3024a5a6414a82a706b60a8c07583b305625a64153814b032a05cc0bc82c92a560774ad9954903b657942f6846900220d82164c2b1034e29346f58d8702261fac6a58ed3029e071c92342a7ac060ac40d38a4d1b0e1fac3488ed3263a071cad992a8852b03ac0a083b3277a0d5c075814107664ef409280eb034e0ac40a083b32d320dd43a6872f1e060cbc15394df1ccd09f60b081f90665050615881a704fa365cb01829506b64ef4164814110f64aa214ac1a7056209f40928de30f3a03ac0c093f3052a1a543df87c90ae20ac46cb960302ee06640558729199a5b2c69c8e83072a0f7c45093bb109627fe0e392ac8f7f049435f86bd056203ac3ce87bf1b0a052c2da8d088d2b0a5409282a3034e0ac413e8de301d61e743e395d10e621d243a1857113fe1a54684c1a701d605dc0cc80ab1a110a5609282a3034e) (ReplayFast.packedGroup 6 0x217448c813f07e60b3402082af056209c466d834f03e60c14b9191c30bd330f46d843f3a4d60cd415792a304e207ca09fd341268a4c6495682cd0f4a04fc38083f30bd21a5c11c823d23064514ad195dd1b61186632487810f0a18342f7866d0c461874310816f039a1b0c9568041263218649a246c38c921e043c2860d0bde19b4311861d0c4205bc1ee81cd056208e466d905925964b3c3d28dcf170a1fcc0759219187a05d40da8ded1b62488c0918c50839b4d5495e937326ee1b341669375264e41949b582af0562210411c81cc87bb05bc06886210c3a188c33685ef0f0a1e0432483dd0d86451c95e937326ee1b3401a9375264e1864832885726d64f14362884184e20a240f992f08d8719243c285ef0cda187431080d107ba05bc31187810ede1b0c9659155274600d421d9387291a4a441a783050616247498646c38c921e142f7866d0c3a188406883dd02de188c30687810ede1b0c8dd9159224a0b3402081d1108244ea361c6490f0a17bc336861d0c4203441ee816f0c4618343c0876f087600dc36192c1271622141668619265a210642d885d1216246409f870107e617a471e86968d8700dc3b7948d20ca49ac3669293274e0d3c182830b123a4c3a1eed36326aa4504366843b26ca41949ab416f8c3a188c3c2878102de0f7490391bd23750f761ee816f01a2187431187810c922104b9187530e9a1b0ca018885a70e1e949c54841a3ee4b2c104930c8d871fac3e88f81082e3dc21eec7810f0a18748eb816f82de03443c283dd10821b0c8a0808917d11b0e42083dd02de034430e86230cda1e1432486c30e963dfc5f4808920c2452c20b8f6e8d8717bc361821527ee49aa420ce5902de0f7442080d10bde192461e8ed71ede0cf478a87530e9a3dfc7c686c1082e1ad49c448418c421e143c0884124323dda420d355254a4d9a1eec16f0f0a383c1ee884126320d04710874d0fbe39b2420c3dd0f0a4c6430e83dd0f02188c3c2956302de21021eec16f01a2188430e86230f0a0f7444287f324b213cc2738c2322da300a442c3dd02de034431086230f0a1e044428175060e14d477d83470a6a305427992c726be0b4491848858f0a187431080d102de0ac41ee87f31d8645b461e81b502ea22146268eeb1806330c2798123246131362738c4c910b05bc3c28841868e0d0476387df0e9a3b9a1eec7810f0a19b4311861d0c4203440b782b11dbe0f7472c816f0c461e143c087df0fe63b0c7708885187a3c1c0d98841077a363a61ec6230f0a1e04b9a4841872a06d41ef884119c1221604080d10f0a1cc43a6874b036606d40ba83071a56221479e97551e6922161ca83b9110a0f7c451882d1226334c0a78c3c9a573bd46958bc305c63b1a770c34706823b9c3a697351d8d0f7626987df1df23b841a3834107ba3b9c3a68ec705fe5c041d495dd023609b464b80ab0b3a06345eb8845011242ea77cc7df20c23cec773c34706823c1c9588f469dbf1e043c2866d0c461884068816f1c1e183476f87df1dce41847f98ef91e7730ac04491409df30d1c7588f069dcf3b841a3876f1dce02248a39159224a466c7244ee797863ac460a4ee1a6ae4d5421d91409dbf1e043c2862101a205bc3f982af1cb23b0c90c8c150fbe3fcc3a6874b07aa173c79d8feb1faa20041a08417051e47d406f81b31af53b0e0758c229cb319b4a724e498082074a707c7810f0a188c70782ff04720ac40ba8de29c7b08e41584e0f8f0a188c724823902de383c15893189c1f0d04763874d09f31f7c783416f81a2188430e86230cda1e143c095a32b4a09dc66d8c750f5e16a40b784f91c1e1fcc71e8e49868e3b7a71ecee707e61a4c15893289c1f383c3f98ef89c1f0d1c0e392b70d261fcc7dc44f989f21fcc72c44f989f21fcc72444f989f20d1c3f98e0e89f30fcc27384f926a505be0b78e071c56389c1f9937726aa0b3495e416f82de3b3c7ad8ca11bab071c140416f82de1a4c7658f5f038e13c427c92c682df4dcc1f98ecb038e4b2a068c61d0c4619b43c092b502de3d546e095a32b4a09dc66d87b118ea326c7648f4d1c4a3d2409181c7016e1a4c91280d122ed05be95a861d0cda1e040b78dd70f5e16a43f98dd482df1e043c2866d0c46187495a816f068e3b0c3f992b3038e3b8466d87af0b5238f2770c7df1e421d347d64ec38f021e1433686230c3a4ad40b787f3068e3b0c66d87af0b5238f476fc1c725653b0e76187df1f593b0e7d282b5068e1cc43a58fa111064b320b7c7df0fe64b143a68ec31dbe56940b78dd69dbf3b849298ede82df0d043a595a505fe3e947d092b302de053c966c1b31ab505be93a832b02de4ba41059140a58b3eb4ad28ee29d873c84ad28ec2a56b188c33687850f024ad43f58ec91b821cc43f487d11ea23d5c3a6874b1e123d3c19e82b50366220c6a052b585fe046c3f592b51e121fa43e88f511eae1d2c7a792c52c3a35041e1814f0b8a44e2962c7e903663d4295ac74d0fa23d5a958c2b72e79475e8eb9362a55f21041ef52a78562378a952c51902ea48ca94ec209225d4a6e08d85348d8744948aa8de304121b34898915705121b0a935d2cb0d9a4b3292cd2c7229a08549ac51f7a3ee08248e152478b9a55c290cc1750a69451679f9468a25348648949145041244d290cd219042a083c9535219a56e)))) (q (q (ReplayFast.packedGroup 6 0x4dfa701c3eb07d258648094df98b4e57da6e5c5e10bbe16326dfc3531b95313606f937c94bb0fac1f79632946b02ccaae4a2d8f3a173c9ee490d87d64e449d093872416130413a8a5c91ff14641fd477d80865b3a3bad3470a7a49b2357c5ed0bee1aaa045c0f901151a5e02393c88c1f14c4ac085328aef1df46d7434f8efa0d3a19bc45f0c425222175c0530066591cb05403380661abc873421b8e9e154a019c3371c3a15dca8f890d05d600cc27b84a521de1a5c36b90ea806715dca8f9063066e387417690bf189a218422e845b089e405487590dd1cfe00cc10d90ef0c1e23fc3ba864f1b7d0bae2bb83371c3a243438d82ed217e313417584ff0f361e741fe8a2d0eee1dfc87c864921d528b67d18fab0fa63ea2486ca2d066d15de19b862f0aee161448685890a6628b6a8a951b08b6129451690ea921b0cdc486951508b643ac19b890d2a2a117480a8337121a545422d951b094a3bd410d8a350f261e6c3ce8d2a946b1df487b490d866e38741bd83892a091abe19b86db21de420c8574697921a19da25ac71b0f2510760b88118866f107419b90dc883b107478884b51dbe1b3487e44b58dae107619b841d21c23b1c855441d9e22107487d8ec7216510763d0879d210a1a5c77c4337866e383a1fac7a10c8e1e7436043378f421e741fa961b07ea1abc19b84b50dba42cc73f90fb0f3a107414786c6883b28d484c861505d61e7482993f7083a539c45c9033283e380a1fad0f3066e12d435783f50d9e39fc36990fa87eb13043d0879f037a188c1fa860b15ce121424387a10f361a9c6fc43f58c46130417587a10f3e1e6c32686a70d9e426c92688b9216a507ca7390350076121c1fa8f8f07ee19ac28a86170e4a4412357c337096a1e843cd86af21aa188c77086af21aa0cdc86587a10f3a1b3cb0d90d88d5f0cdc86584b5214e1abc36c90d68d5f1e843cd862904b21aba770c6a721ad39fe3d0879b29dd383e19b90e69c0700ec7734df9a06a539c85a4dbf8d9643ca695cdf90fa237da675d4190bb928b636b90ee866f0cdc51690ea946b1e843ce82892cfd28b636b90af0d2f3b1c8774589809e543225fc64d065d0cde8578ec7066e43bc31191c90d9a43ca19bc3371d8e162434b86230f421e7c3cd81bd0cd6182c81d801903be380c12b8a2d19d634ac6de84bf0fa22be225fc0270f361a3c51a8359097e40e481493b7041e408a25fc48b01f2436425f904c9b7b2634347896c9a571e843ce8f06945b1e6c3ce8afd145a2cfa675c6b50f362b9c5898a2d8d1e43ba34bd01508c2162627e90af066f16242bb8ec7039a12f2175c33705d610d434b95151bd912d62c48577096e03dc25a4697945a1a5c027813d1c0528b634b84350cee0cdc175890d1c3a37b2486c5770b0a596a34bc697066e0bac70790de8d2f0cdc17590150882437219bc2eb008a0cdc7018e1d0d2e34ac86f469785d60cdc70e80451c061a5c21c90ea8d2f34ac86a433785d60cdc34b90df145a42aa34bc90d00da0bac836806f212201ac827857f07060e2467581ad06720844185832d16f6339c06f8db6866f2434161838300da01bc3cd879d07120cdc6758339065a4254838830b04221a5c6de87cf1b7d33ae17584350aee161469590bf2a2a33acb204337866e43ac516c90d00de01ac21a838d0706188ca4482a5055d0cde486838300d615fc03681ad00de0bac1c683890b0a0a6c51690b30c92191c19b855d216e411c8448e7f20d528b648680210f421e7c0de860b0c4643aa486c43512190e3e0dd8ff085d710d47af8fa51e223cec86a857f07d606f42bb87a10b120e3c3178a2d22023bec84c84352a2a218470e8ee105d643fa770c2c305da3b82175c2c30b0a1bd4a4582eb1dc33b848614fa59e76434c62686510da243ca79dcf3b088e10d47afc92d20293cee8758f11837a188c43f4f078d82440a77dc7a10f3e0fac78841518872054277cc6d1216d21fe3d0879f07d621fa77ac6d721893b9e24583f69dc31ddc4784ec78f421e6c7634edf8f421e748424ec784b255aa72cc4472939383e8758441202937b680a90dd0876434a3bac77f0eea4322695d0dd0872434a626c7a10f3e06f41f4862f0c15242e3bf890a987b545427b951a966b01bc48649198c56453a485c61108724cca170c2e12a7d19a631c8668910b1e0497e4113877a0e5415a83df02262282431c0e72b8521763ce8b3490b719243394841875a16a4acf470187524f4cb9f86c48d870e1c1c0832c8d2f218ca21461988f212ea2f4ca1714360cec50a43f384ae54aa0e6c25729e905be6d987df1b7d04fe366934281a30f7472c80d10f021e14311861d02de0f749c3935725824e2c3d282cd265a0ac466d85e881a319243c087850c1a17bc33686230c3a18840b783dd039a03443b7861910ae216c42e93c51216246409f83f300821a5c9b193a3055e09c41a781f3060a5c8c98646978ede19243c087850c1a19b4311861d0c4203440b783dd0bde073430c8857278a216c485885d123204fc34b86cd26ca0abc19a827103e64ba234bc76f0c921e043c2860d0cda188c30e862101a205bc1ee85ef039a186442b93c510b6242c42e8919027e0abc34b827103e61b349888335274d1a5e311861d02de0f7406886490f021e1430685ef0cda18840e6861910ae4f143b7885b1216) (q (ReplayFast.packedGroup 6 0x278c53482d502462a143a683572b621e3437a801887db0fb43f98acc80431fcc01049698fe62ada4b2c5dd129f231c47b494787625082304c1830c1124fe1eb82a2921b50ac35984ce9107038484f4835906a1772348c03329e118263ce908a8c0b167437d93d88c03244cabb851e8bf7228cb2f45f38442039cb6f454389ae5682263c3b3033113162d996ac89870ad419f87371105130639595de87df14f494a40278b5e14c200cc019157e16442dc8e030a0e2aac28f84e1287d008600c8abf07da2b340108027035e25944f184f5155603bc06f91ed24060ac495c84fe87db1fa41f5c01901d6260a1f4d09f285620fa193c71b2ce906ae1e89042827f163c2b88019157e04fc56685b30b5e16dc5528ab1135213ac70787ef158a380cad885bb0a0e2a142ee88f311ee4eeca0b882b0956278ca9e87310a860514a2c80d512ca02cc081413f80321fa455f402b9092595a00cc0190c1216a4015837928421a2c046894e805704fc1938608803304fc0d5802b08c2182409f802b09ee16a430085fb00420fb41f783e90f721b0400c83270b024ff480983eb127e03e481b43eb8f721ad473f43e9827e00ac27b8609035600642d485fb0be6008419383810b020de49fe87b307d251f43e443e98302060c58c8afd141e58b44e543278f36372a00cc79b0032498c6e5413f87da18242d483e9027e12dc01380191bf21a940da80c8827f18042fd860915e21b042d48ded0bc61744773813f15b22b8456a896913ce1ad426b8326827f06d41f583e908ca04fc0ba8f06827f182457881ab0b52178c2e686010be604fc35583b10f6645d437a8019004e032c1f583e908ca020477385810f3617ec0bc81710ce22104a7f80630d220abc4a384c10666001c15984c313662c045558a71068e52da261c5d10c0217ec36084c30c0a13144b28ad313c62a941e580b31fd913161a387df14f9130e26184e509ae25b2261c97326b913061f583e908ca020430485a90bc63b9c2e885cd15e21304486897d15222c1417189fa898317ec01088130c021b04262820909822aac1a08a8c8983130c26384c123b525ce2e885b90d6a26fa261d3090986478a4a3ca1d0fbe28e2262c5fb0042204c1f584c50412251c4a78a2509ca4e0a262c6010bf61b041f592f923b24c042628e7e928f082450c490d87d622ce9b493570a7a49d2348c265045618042fd86c11cfe1a444c987df12c91a4694384e514c21ad499d413f87d60fa423286090b52178c77385cd0c0217ec57886c103560084a1087af06ea0dcc1bb83b122ea05e40b882b106620a8440992dd027e2432304c6910f3a37b430085f30c1222cc7d28dcb0d4e36f487648b38c0217cc34885cf0bc6169c353860912e625b46de84d72721182600c86911166009c6f681ab128e173c2f185a7019618042f986a70c122c4c4e28af909ca02cc8cc46098032009c06589990c121394347919d0fd602cc4d449998032009c06589b315ce263634780b309de46724a3c8b30f3a18042f980211b964ff44a38ad9162613dc3538ae70d1e43b24a3c5fb0be619cc0c186010be6006401384f70d4e032c876898d14122be406f901d01662712459c1810b5628b2302c027004203bc4e589b3133218144a346918d222cfc3f58ad28d231f443ef8acc8c0b139435a832781be48120d5c6010bf617cc1f583e90056118c27b85e103560c9c4b989470302372c516879b0d82264c3538dbd0d6a440a193c3e907d600ac23184690bbe06ac45985e1145a05e419381b113521f7c4e54327805618042f983e907d6118c27b84690bbe06ac4598dcb0f361a9c2f08a2d00660e341bd83890042181401380ef21de0c9c348826d28aa3c1c17c872d0f261f8c52143278c0217cc35385fb0d820c9a459c4d30102060c0c0963d133226cc0bc85c901be2a4cb2c83cb134506ae1f483eb0056118c2f0846909ee37b430085f3004e0624b2281ab0f36372c0c183792c7a42b4a1086ab2ca610b411c8a25129e273cb15818307d202cc4f6904b116640fa0d5c3e907d600ac23184f708d2009c0c496450bc218042fd85f30d4e06ac54f8dcb145a0dec1c680330d8209b434890fb0da2440a54fc3e907d600ac23184f708d2009c0c49645035618042f986a721da263634786098fd62a920d5c6010be61a9c57c898d016606ac6e590ed0dae40c20d5d0350dae40ca015cded153e37b47d585e1005606ac0c19072805737b47d5802b20a217840d5cadf1b9500ae2f086090056008400c802701e24ff407781ab15bf28b43cd8ae10faa2b7a7dcc5cd0aa53eae6f687eb0fbe2b7c5708af18b5253424dfcad313265b3450749a3937e26644d989cb2b620b8c4d14327967e282458986b501be0c9a4f6cae701be27b2521c68f15e11a46347869114853e9627b89688eeb1dd49964f5f8b9a155250cc30d14313cee99892ab047a45fa788c6b901c247ca783c3e907de248a77cc5a91deb17342f14ee78042009ca294ee18a7a45ba6f6cded086a008400c80989c1f1fcc7074ec78ba61632407c71307d20fbc4074e0f8fba2b4a6f6cded086a14047074e03956e1f745698a5d8ba629726f6c3e907d637b47018dcb1c1d39fe58c87df1555372e1f683ef1b95383e1f583e91c1e451c8a584372299383e1f583e91c1e10fc222936a9c1f0fac1f4936d0876) (ReplayFast.packedGroup 6 0x4234afd895493af1bd43898ec512e926861ab899f077a0e544eb8a63134226bcb5a970294c70ef41ca83df147b0ef445088a3277620b4b53975b15c528861de83952b161c4c1ef88a111464eec41696a712262bfa4ebc01f004a06cc07781790bfa17d400b92b901920ac44eb96911f4a13dc4e3c673138d275e0bc85fd0bea0ac4b4884f70ce6271c50b96f91441271e0df81bd1661267e0d98017037a00944d28961073e267c1ab8a1b15020f0c55397030ab62134550882d257228ec0648a3f22f609dc0e380b1157e45c24cfc961134a005c00f802501de2a9c06f899f2572032c55080b322c9267e4b089a5002e00940648a3f0162459243ad22125810f2616483c913be0d1c4e643c98592275c1e485cf154a0a8c40086b310ea29b419d83bd133d21d657884d3154a0ce44268851105a244453182772e4a0b121e4c33913ae0b242d4879b002e00a40de802514e60f24ac592b907621c4c065942127e6050c345808d14360cec5358875147a02cc4e34a3d837e070c5438afb065a0514b1f4875a03e0b2c81043c994e606fc0e0887514ea172c1e58a3d134a28fc540839f01622a3c41f93bb126658fc9be83c9061e03547328a54947b29d41ca833b147a26840588a8f107e4eec6268a88951f0ce400b8a630316046c7f84a75959e0cec54b4875802e29cc19c81bf03860cb4197816d02e23fc400b802501920ce40df81bd056229d47f188751f4a289c091916694eb16a430185fd0bea007c0128673292e1ebc07786ab09ee5a42539c339037e005c0e18961131e0cec1de85cb12ba0cb40a2816d03423fc453549d785920dcc8bd83b713ae2bc4539896114765dac5534a7385920dcc8bd83b714d61f7c4c796a71629275e1b9917b0c0e00a44eb85130b5250841c0879b0c0600942ef858d093211fa536ccf5150129ae426882d1476298c5528a6b1226271a535c7df1645275e1b9917b067206fc4668a63107e4eec4eb4a6394760cec4d08913151d28ee4d289131559275e0df8339119a0edc4cf833b12c25a9c553499f92ba5a9c54448cd82ca2332164c2c914e606d44cf81b314ca275c4ac83bd147629b441f4a3b92b25974bad901c859329ac19c81bf002e070c8bd95e31fe20dcc1c983b1133e046c51d81b302da275c4ac8adf065a02c453a8a630592062a7f5c4712a1d3a7638993c094d729ac0d989d694d706d4532899f12b20ef41cc8feb14764ae474e8a6aa03b28ec95c8a6a9fe316a413b87130a6a1e4c299902724893fae0d989d712b20ef4b2f88a114db4eecb538a6c9fc706fc0de87bf13353f560c0879b07664fca7e3c9af01be26524e3c7df138d3eae1b9832c9f4b2844058899a949f26ec0588a4e9e0f0cec480480d94322032773c75b15c13b1619d8fc69cff135cab64e0f872a0d1c1ef4e038c9652426fcc0b50166319a504c2a114120a6a6f6c9351421374e00d80110195372e15b959a9b7b16941fe83090b0614c26d7c13d229d36a615b835305f934e63ca859b11310fa61f49534967f170426f841709a12c66119911e96271d2435f9122833b05140ce4b058c3e50a2580c75b0eaa182a57ec5bf1ed52be605893fb2bd92b9e28385dd293e147a570c5d30f8906562db95a32bbe2ac40ca4adf8b5217342f182770e26453cab0957100a2404256cc3ad0f6518062e785a90f922aac40042618b3a048c300425184a209841c84ad595aa1f443ef8dce95ab37ec3f58dd08ddf1924377860a95a70c3c18592e4959b49cc1869254958b26243f58960900b03ac4bf4291866e191c30e94eb05210fd604b809500590a4633e86470d82512c1ea83f5100a18741488abf0d521e0438387c901d216049f946a98f6615c42bc87c927e6283a148c6a70d52097412f91c727e6283c3e4857105212afe12e82b08cd3184402d82131cb2206c3344ab7ad321fcc3f48dce95630ec47f08cdb28421a6c3054aab8c9e508433e89ce954b1d34b304a9f80ee234a548c67d0ca2182a045d1b909521cb202bc0570062022a458c74d11612a3606f847109b2495a542c5cd297522962df88a50bb91d8e3b4887b0ec529f60268a2f082618ac3db4a718cfe028423f4019803234e2534c0192e950ed600c83b489d30064274454f8032153a0c9c01903250a5e00c829694c30064a5c47b580321ed252ec0192cd903a600c80e8948700647624a3980325bfa42ec01910b928b600c94ce944b0064b824a1d80323f8a50cc0192d2d283e00c91be94130064b0a49fb8032599a40fc019103d27b600c95f293cf0064abe49e38032496a24ac0190929273e00c8dd28c170064305402d803200b24e5c8af0bee11fa4e2c5d30e961f124dfc04503c126ce023840c935318e4a0949a38c9a5c8a27dc033211241dc105900e868736a46d583431b5d0f7633b864907ba19ca244c1c70485121e2438489233212148ca44898912122c9b64487a7224684243937287d70d4ca7e413f879e05741a984fa80330fac7078019027d26662e787c493270f444004935926a264c10491ca901f0e344074993a5aa083498d49838cbe5a9a4bec1c722e125ce2de85dc92db16fc2ee4969a326063a407c03304cd09061d182408c134f840d143ed8d2657d209fc7f30fde2b12010d193122500661f6880f00321fcc558401994ba25a41f680210fe626a409f86092d5a))) (q (ReplayFast.packedGroup 6 0x3ac3a080ed0fe62a041e885e481db06fc0de8305131e1e042f2815f07aa1f042f480ed085a284a3a0c3c901d63f5415686eb87aa1792263c4c70bcb1fcc3ee8ace874b0ac41d244c787922012260c5bf21510f3e1cf9534874b0f3c0ba81790982131c2f2899d074917960df81bd22e245e4104917c898f06f45088a1f142a02d48b89167059645f2260c1c3037a51d21e7c3c9002e00a40de83cf0b6e16bc1d281b712f2284451384c1075a1eb40a1895913410f3e1e481bf038206f41e784c7074a06dc8b3917112f228ac50d8a11143e266c2768e2f01aa13041b983ad0536285450982cb13ad13064d585e4879f0f3c26045e59456286c3f08a36898306fc0bb816d12de285c5088a1f016a1baa1e7c3c9037e070c1e781b702ee58ba1e7c3c9037e3f541e683cf01da5a4409a8177026e05b42698333098217943c095de8bcb06fc0de815f131a28ac4e68a13143e02d44c444c18bea181c260442dac2e47921e4c1b5085a26943a085e50792460a3a0c0b1016628fc95c8aa0879310b44f48ac10bca16a43cd86030382070c0de82af14360ac41d892b904da1ecc345808d0e821f5c1ea8ace874b0e941e4442d8bca27a43cd85fd0bea06fc0e081c3037a27044dd83d510160ec413683910ce2282c2169078901727a40d987f11402293c4058b0a937706cc4f485fd0bea06fc0de89bb25720ab433889ef14171fc451849bb93d226ec3f88a5f14022bbc502c0dd13ef13bc4f9d70d2eb526ee3f889ba93df2cc449a49e990820b124e0c7df0fe22ce24c4cafd01ba4f8218cc3570631250eae285e2835726bc0d589490b9a1d2c4a1484782da15621d2c0b1016629020d5c7eb03560b144d742fb8a0e09820d5cb29129227040df89e9075226ac50283bd0b8a0bec423883f277612ac0d08a95028a06ac1d2484795ea5d6c4c442fb929227a41d489890b4e26ac2e785fd003e070c0de89af154a0d6454a85e305f60be44238361128613dc3c094c91bde2b724f4c94914a22ca42e789c1037a26bc5528eb1152a2c7c2ce89ef15ea587c41f93bb095627a24f7c5a70366178c5878a0509a65c544c449e98366281211dc17d1142228c44a882d04763e1a4f2c20d201527063f589c0874b06fc0e181bd06a6489c1b982f9027a0e924d5c1831355276e0a78b1c93af0eec6a549d1a43a4a54168924e938f1fac54a49af8fd61fc459b49ab8f3a0f5c9f949a1a43e459c11e922e92e7138c4b9499d8b6e131a4c7c98f133a2b34932499d86262b4c96a498fa6462b4c939498d837e06f46f64979837e06f44bad179221a082c8b8496f837a378a4aed2a9226e082c96a4959942a048c4cd49498fd626724a1c6030bfa1f244b787c491c32b243e88ace908f252450240f194aa180c2fe801f004a03c43628f11154d0b161628847067226344ac898911c206d40b9835702ee250c4b0895d056a4f7c4ba898f11424eec2558979133f17344cf498f877a383c4a6498d931a1fac4c7499f8b4a14249e087830aad263e4c6884706720b1453d81b306ae0e545028a95077a0f7c45093bb2e062c3a4c6c2c51592211c19c8a65074206d40d9835702ee26944ef8a1b15020ad41e193df155a2a9c06f85c92d4e156c4268aa1105a54240558dbd2d162a6a423c2c5158a211c0da816d0366046c4c782c5133e26341628847023606d40d9816d0fd6267e0df81c3159226944ef9523107e4eec55396a72e060edc1968a80908f263c1628847159226240d9898d940a0ef44c6839507be0cec54a8aa5133b1f7c59d498d91424eecb538b0e92930b8c58748e183662522423c98f058a1fac0df801f005200944b081b50366277c4c680ef154e037c27287d1159e2a9454082e32e060204426817b105a05ac51d85090e9614c442388e11509265606f95ae931b26944b086030bea005c01285a70bc2032c55086a71319263e1628a7b0fd62992470c5fd003e23824b7c3d50d8925562d285e2858b06d4162495182fe17247f543c9933a02d44d542c989ee178a163c2770e26129429a42c5859217f42fa81b307921794162899513be25241cf82c706ae05dc4e689db07720f7c451882d12265d6c4f989e922f609dc6de8abf138d0b1e16481b3058a26544a489df0bca0f242fe801f13de0b1c4f492b913a202c427287df22fa463c50582ad09ee0f5415189e5115e27dc20b918c858f265400b802901665d6c2d0847109b2211446384930d1609dc4f98143024645a2162c1b307920b244cf82c512860b1c4b745e5802e009406492b90bc90b1e1ca82c712a2562c4eb895d0fbe2a944c742c78b920ef443183df0fbe2554450898f27762a941ea81a112ba0a8c0a78978858b007c01281b301de0b241e489a1133e0ef41ca801714424ae406482c5147a26bc4ce82c72d4d0b161de85fd037e005c30381c322f609dc7f88ebd058a0dcc345816d0cba0cb456f876d0b9e200457886b309a60f7c45389110dbd28f600b8029028628f406f8aff148a048c0589168947b45948d980b102462922510c01f004a06cc07782c9079226844cf83bd14c6288453589aa944328847e391f894430ef41ca8a3d1442156cb2f8a4494d70e549578ae894c7180c2fa917b04ee0ec435549a186ae267c1de83950b5206cc00f802501de26844a1895d12de275c3d9958b06e60f7c45093bb0562) (q (ReplayFast.packedGroup 6 0x172451e895707aa574c30086b307660ec4264894512a62c2446749b181be03745728a5b146a0f544d88a5587661802523c3bd122e2b944b88a61146b0f841f2975b0b4228d248bc3e307ca172448b81a2947726b458b83bd135a26442e48a6c935b29542e583e307ca26b426984f715ca25ac06f8a62935b29542e583cb0f2e05fc5358a5d148e2b94b53884d147606d42ce89ac948f29745358a490b961e5c0bf83e707ca4ae45388a61148e29ce2ce92492cb929c653585cb079629b61f183e501be5a9c428940f09ca132a52eca4914ba4ae42d485e30b9a15f42bd81b501861f7c55740c387fa030c84e81751e7e57ba52eca5514d6172c1e583e307ca2b9406f96a710a2503c52e84ca94d71f7c4b14a5594aa172c3cb817f07c60f944b886b509ae13244678a3b0b4206d44a24a6587c20f9c1f285a10166226c46184ef091d29860da89b094ab12042e583e307ca29745308a5514c7132c46a885526f9298606f8a558fbe2aa2528d3bb2d4e2c42524ca510fd629542cd879502fe0f9c1f28a3f12c6298456885cf1492226c41f821d05922a8a530c17f07ce0f941e585cb1a72213452fd6a71551295655785a514be292452a85e30b9e2b4252fc3cb0b961e540bf83e707ca2aa451f8a5f12c5295627b8a5494bf168ca6d96a694ab295452eca5d09ae13944b54a5d95ca13bc4b84a5595461e540bf83e107ce0f942cf889b11861a3c2464a51962205fc1f383e50b9229442e78b3d0f2e0f2c0da85df1316270c56596a7073221342ad882d11322bdc2ce8a1f16411d7e3af855894a306d44c589c315960ef41cc855b15ee0b262d382c8949f0e642ad4a498b922aa2522d54b11cd290e0a7854111ca21542554a418e6e0f0c0a78908947f06d44d348e987a2180246dc8db11d128f62e480e707c60f9426984cb11aa215484641ad929206b251dc3e507ce226251cc699085928ce3f18ca8945732a43e88caa8ed716a450d94210f5e0dcc1d6862b0ed654ea50dc4a5149928662d088f8941f4e2429e929293f7387438d951493db08c405449e793ce450410592b293cf08241079124854b08ac15249df86fa4fd23d6c64929d60344bb94017802e1eb23f0c0170fc1203600b880c87eb005c1fa49cf802e2a424d7c0171601269600b8aaa931b005c5584195802e0652300c0170c0121fe00b887e8033005c00c43b5802e0ed24c2c0171e01064e00b8192852f005c14b4961802e29823dac0170f690d5600b835481d3005c074494d802e290a4a4c0171471249600b8948922b005c50c48ed802e263240fc017141d201600b89fa8dd7005c40f460b802e27b22fac01713cd179600b89148a9f005c4764495802e1252263c017139d10b600b860a805b005c016425184a2077a162c065288906fe49287b2837b014ca8b40ed86b20be200bc0ed002e06fc0de92ad25ba082c104913b02f24c620e0c5cd06c103b60e080ed129907064c28a1a83574b4c0d59315041645720d5c219041a44d2014c3ad0e5500961ca842c803f0d1c6a540178dd628ac40285e5055e574c14783d50f3a1bac2fa80170382007c0148025135e2a9416282a3098e153c0d589a512c22b245538ab30b4613940d9816b13be037c0a7903d11f2217451f4a2b8fd21fcc56445e58dd617924d7c9af15921f8c560498594661fb44c28a2a93d31fa40754985836a06aa43dc3a910f51bae37589e913091bae51d879b2c6e1bac15783d327e528ee1d882b0930b03b44c287f112c125fe1e986028dd703b44bf81b71faa1bac1574a378b6206da518c91d1e05289eabf95cb0f891a4603780450c5a1a42512c10900be1fda510c2bd2b8d1626317858886631d1c15f8330943f15f42bd909d205e030a50ec5e302ee509a50bc0d119b115be2cf84710add28562d78a1094270ecc7494a118c3e18743d749798ba628421aac35512f117f627185fc84a300cc12849db8786276a302c1230c0923fe01f88fe942305949f74a0b806642e245bc033116d1bbe2d28ef48387070c37748cd86ae2332500c5af1d39275e2d29560939b186c72448858c3e2212405c37f1015271e01994f68943128453849bf8c4626fa407c37b101d27060df8efa93771a74b4749ab88ae52ba4d0c033200d266e019908083df06ec0f7498d8f3658124bcc3cd14b90ae61c382b892df09646fa4959874e3bc2179c03305e525261aa8a1c85cf00cc173466186b21982470c357245507f61d881fc90170e3451247e18ba614a458c8b008f5b174c58087c88de70afc37947418e260ecc09b90572cde14d4174899c8c0f0af40ab92f28c071e6c7a045e987aa0e422f2c94911c1131e4e38a80885b0ef4a2f84aa87931bd476240f181662622076c4c701da0ec41e489ab085a0f5440284f50bca02ac3f980f08bcb03b41d8842d07aa07040de82af04c910b607683b113560f247ea81b681e329544c489de81db005c01280ed019210b42638fd507aa0f2407887f3100910b61568017004a03b40648fd507920f542f280ea81db0f240768804874b05dc29840ed8fe603b41e48abb074a269421685e88bfb038471745e9947e180c2fe81bf0382179471783d701a6035436282b1053510b61e48abb09c62a9a1d2c3c9157603b40ec85e481db0f240db899d026a04dc0b6817702ea0ecc7ea83a50b6617d430387b30e56) (ReplayFast.packedGroup 6 0x25941f0c4df0896030c1f083e515961fa455e43e587ca030c3f98b2e87cb030c1f287ed13010f963f6891687c30f8456880c30fe62cca1f0c0c307c20f943f98b2487cb577c38395a30c4a0ecc8bd851d0e96271451789cf108e26721f0c3b322f6030c55783e10b222af21f0c3b322f62abcaef86f501860f841f3851b11ae50ac3a089c515521acc55e85bd07c91d06aef86f507ce0f841d9917b155e146c46c88f503b2030c592895312da27e228ec7070c4a0f841f189c5139e4daa26fc0c3136e1fcc4d343e587c60f9427084c8891f0f5c2ea444b8896269c22580c30fe626da225c0c308961d0428e848f035e27ac55184df14762b9226fc4e315c9123e3a0851d0b76123c276859309be04dc46883e107ce0f942ee90d1219a537226fc59307c20f9426f451d8b76123c1f083e512d6164c28e87d309bf137c4ce47d38b260f841f3811b026e523c4bb451d89aa25c2247c967091e25e42dd89970f2a1fb455184ed07ce0f940d785dd13c223cc0bf889a891f14744b389970186260457580c3035e123c04389fd130e05fc2e285b111b5123e061879507c20f9c1f281af13fa05fc2e288e7118e1f4c2474987818602ac05a8199075e292a3e9c0c309b22c1a28ec9670186112c09b81350236265c2dd8991130e0f841f383e30a3a235ca0b82e50e621fb43e989e12a7a2b424b3c0c307c20f9c4c58af7165e13b42dd859312ce046c09b948f1641259e0618b2f0b2616ec27683e107ca26c42ee88f5118a123c05a8a53075e06642d881af1642259c50349b181862cbc2c985bb09da0f841f284de932f030c2ca859f15d5236e0618b1b11b629da4c8c17f0fda26423a0c74112c61fa44cb819b12c6262c56583bd1622138c5234997932e258c0d787ed13c1265e0d78a0692cf16440bf85bb132e0d9c4b38a5111e5265e2c885bb07ce0f9444c88f512cf259c2ee4991955e236c53349638186112a46dc79507c20f9c1f2859b0dfe236a3a0c0c30896577c37a83e107ce16ec4b287411322164428d88d911ea1fcc4b184f50bb925963f9896493231fcc5574987835e27d24bcc7ed12c5259e2718b1092cb1fbc561495389c22aa248bc0c301d523461d985b714fa267402890e30826189c509487988be4e122e1c0472b1d137e0558965091d112e0758980818721e44b181b313c2030c51f859d02fa259c4bc40c390f2254c43c8963122e2ad42e285c315a2030c54e83e307ca2aa406f84df2aca132c54188d1154a23042258ac28b87170c43c8a3e8b871f5c43c8ac3155e245c43c8ab50b86030c54e83e307ca06cc4f083cb130e2b2c3898aa90d6a1374264940f127626d43de8a830e620d5c3c649878796245c43c8ab50b8605f43cb83e707ca168c44c884d14be258a4b3c87901862a7426f8aa8922f264443c898715a2259c4d381b112c6278455489170786423c541496790f2261c568899102fa06cc4b189e112ce2abc2ce897995520f9c1f183e5122e037c2e483671489259e4bc8a8312ce2aa24c8c87901862a7426e8aa8930f21e44b18aa91362235442a8c4d12a525ee23c842c92cf0f0c48b48798fe221e2225c3e107c6198c26e844a92bf1734a1a46eb8dd600b420485308e431c849f449578b8a290a4a5d0450a8121e60d980c310f22b6c501898709e628ec586487981860f8c1f288791296259c1de897109ba17244ab87df1322173cad883d52ba2257c15186b3138625ea43cc1b5132e29844ea8879114127561cc89f1077a030c53683df0fbe1fac58b8a470b9e56c44208a8b067629ba43cc1b5132e030c536887915162a944ea4879836a265c4f880c314da21e44eac7df141921e69dd84ab160621e44e282a30d660f5452d80dd04f2079c5114997818629b41f183e50fbe28342e795b11476265c4ee839913b22284a158a710b8227e44e282a30d660f5426680e113a927661dc83df0fd60cec503884113b129c61f183e50996132407086b32ba22752536c4f309ca2b5a535c42b11a617b4008840e94cb103c4eb4a4980f622ba4abc971137a255a523ca07122e2c42506ca0d162e28ee1de8916946b195418149d3881a102c4e4c01129f1245e06f89169387132448784aa937b039c48b49ad89fa2bc24a2c38106f21802246c3d50c01030e0d980c309ee134c4d68945129627ac4f8848d0fd6281a246c945135a1f7c5068a35132e0f841f183e50766568c300868b07aa275407086b9099a233c462848d0b321fc44fa917b1379030e4a280c3149225144e480c3148e281c0d889c2818727244a283e707ca05f40c481b31296281c2d48af1141a1e5c51d89eb0bc64ae42bd857d0b7217344e980c314e627d251dc9ad128a28ea531c5a90bc5291e2d49432947b1bec13049c9935a1f5451e89c9148e26b44a281b313d628ee51d8a34948f25142d394d1286628324e4ca63135a25144e481b10faa28324e4ca63148e2722531c9450b9e178c2d581b3132d297615b83532b8129260da8996948f1f544d649bd940606c44de4a3d928a06cc4a54a3b89b227c24d8c5c707c60f9435a8f42935b25144a9c1b313c125160bf8a49128a258c4a984d309ee26b45518aa90b9228f406f8a57122e0f541b3860114ca0ecc4d349ad935a25145684953949226b44a28af115a1251652483e307ca28ec57884d309ee291c4d8896b12e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec48bd49dd858e26c44ee87f119a23acc5028d7e93bb26c410f80f10b521fc46688ff91d6609040fe8e5e936303c410f82c71eba26c45168d491ed2037c32f8f810b9e1234ae8839307661acc4ee8ca28cbf037c2e48c4d0d6a197a516c9b1058e3d74078821f0362328c5168f811ed228ec3eb8f7c9477168405985a910823b441e78845118e5a54345869328420ec47164a2d8362328c2d080b30b5212340fe83931c5a3da4798953493633a445168f5d13623522516ce91058e3d74078821f145a3e0435b8f690b8e0384a16835f07d206c46514a2d8b5207640fe8ca3048238b250ccfbf1cbe33447ec8d7f01be2862514ccdb103d258e07083e88d1b26ec21643ed903e448a121c871072a0eec110913314510306060802c81e328ec0788a0683970e641ca8c8283931a340e58242821f07240e585ea81e31fcc163821f021e03c427a8ca31ed21fbc2cb8f7d12c638b447c83ed01be3d7452d8d4892c7087c51681b681e31fcc6518e9101e238b42fe8f6881e33a4465180f12572060c1eb80d32a7a3d7435989631ed23b442de80e1073e0fa252dc0d32a7a31d45284a2d99b6034c528953c93030424007463f800a1fea087c7f30c7d033652b83d5076606043cd886f1302577cad187070e221abc0748a2d0e5e043c16080cd133926061d995df18ea1ed4383898094af336c4c68fe1130303a43a491228c7f087c0d783b3058e35242df87ef2bbe568c7be87070e2218fc71689811d2203a47b4872f22463c3c3a487b51eba02d4b7c498190c63da231fd2b90d363d7440f8f69130218fc748400f82a620ec0074a538fbe3f0a528c74301d1091605a86930489292e35c932e948b1bb450bc1150a252836350869b0859281e3f987dd1f0103c67488ca31a9203c495c8f5c93871ae473f4983942e207a10fc9c31efe0b1c4e1898319a6087c73080b1141a36041de8a06941b06cc5224983836a291243ec1e704f1087e4e18f7f043e28341ea8a4513860b1c0da8cd307321fc4ae9953b1fee1af47ed874d0366207c79e89791b0203444c196a705c63f049dd89d911423e84ab383df1bde0ce42f28792843f270c7bf8a0d13863ad41638a451efe06cc6c080dd077606d466983990fe23fdc5528f3d1fb603cc7f690a10d724234055821f10a24eec43e88a104f20f7c186833b2422483477e8749289a4f3a523c39f031d03c627680f0906b16fc41a8afc948b270c7fa87f31efd28fe036816a94471e343c987ad07b9275668380df1c9d270e51189c30fd627524e1ca3f0fd6270a51fc2c7036a06cc3f58aa51ed23c3c65183a71a920f0c2ad82e31eba276451f8f4e94871df49334a3f811237221a4cc830692334251dc0eb058d265e1dd89968bd7200c2f54a2f8b7a3da24dec9bd1a2d289651280b50166317a512ce47016232f2511c9e9058d28363ef8ffa9307173cae88fdb0d66037c2e48982940f3fb47ed4a0381be35d24fed6a71c9d27e63ef8cd4810b1e7c04249f598725a9c66342e187aa1e741158735018e0ebc0c082e104da17c4b5e804f03c10b860c083af018e1cd41c882e104d927c61df83bd1b0525e61de897893d713cc2728f9692ef25dc20840c3818628923fdc0c30ff507be06181ee801f030c00747f781861fda2f5c0c30bd523f606188fc9007030c40147f981861fe24f0c0b3134d27762e483e88b37172406f83e8862f166c37f831693b3169c27b94d093ab1f447c049c38fc63df24dec0dd01be3a9a4dbc4630caa5aaa4d8c9531ed1269e06e8103104a209c9dd88c52abe3daa4cbc3b91d01262eb5e8762930f5cfc11b9493058125e61dc8d36858f0b1c60d87f117c5254e2e48980858f0b1c0da8978858f2f8c1638987174e254c4c58bbc930f25e44c387eb07aa30744c8c3b10c01254e5f18979130e2a945e8833b16a20e641dc81b316d6254c1ef42c7972a2d444bc8987154a2f445f183b90b9e262c5de833b058e2e9c3f583d52ba61af460e87c9103e31d46a58bfc858f2f8c4bc8987154a2f4419d82b5073205f41dc82211a960f7c5fe88a11146225441687950aca244c83a8c1d1822046c1638af093172f8c4bc88410fd630724c3cc1f0fbe2f8a4bcc9791831260635c80e7211a243c73f49798fe62f8a4bbc0150a2525b61ac971a92cb0d643c749638c9e1e6ca26964d0e02569415b81f092a722849dd908d180d0f9e32a897687cb26944e7855287c7174c1b98379100257fc00b43e18ba614242d7879b0f5e508438e837306f2005cafe88008187030c4b2896285cb16bc24a87ae8187030c4b689630fba2b42061c96d01860a8c4bc83b707aa0f8c52b89bd1551030e4b682e507c2062406181b685cb0f94a9e8731156a0b941f1c95312c50b961f089630b2e0f9c1f18ceb05c90f961f2896292f324fc4f043e58b7616fc2de83e513c125de1b0843312e301dca2c42bf857e589a4b6c7f312c525ae40f87c892cf1d3c3a2842c922f1abca2648e78b5e1ecc3d783750d3e1a6448a880d24c203a246dc50f2df5211e33f94208fdb0ad419f81408f6f1a843db47d386b21e323a0c22f045a553231fc0e9224506564e295a30ca20ecc4e287b50cfa065228ec9af002e2b841ea863e89bf05b44ce444b8c4a1caa1f2c3d705462c0a1f0c3e10fba0f8406187df15790f861f083e501862af43f88b2a87cb) (ReplayFast.packedGroup 6 0x2b2623584650c424722562c76106652b0e11680a8958301b403895708de7143c3794abd91be52cc1994a218ae615c450194b30aa9059e0b38a208de71d643794a9781ba2a5a454cabd01ba22a255ecd7301c2347a55dcea104d52ae689d9319041e4b7255acdb9262d2abe557879295674c6499f821125b92abe2318aaf08d528de3c88a370f252a269638a89227e082c9734a89842a4a724f3c9e71512085410792a293cf279c9744ab18e9e03443394aaf808e3dea556d2c715572aac10b820926092aae9ad820d25cd2aa6a858552954f4fe44e74aa38bda4b0a550c5f1153b17e43394a9ba8f2156254bc0df1d592a5631a8558952303846b44a8993ce44c251bc62d12cd28964b3879093ab09ac314826491a346e473b48a981be3aba3f2c6b71ae51f4e3f68bb28abb038406e8d6e87430e841cf8ca88a073a5c3f28e94818f031c28185298fe61fbc5f34503818e0f9495c87f317ba1f745f5893f2bb2137e5b08ba1096f254c5ef449588e2039ca6943e58fe606563f48be8818f065495c8267018e0b7e3f98a9684cf1fcc54a40c78bb624fc0ca80c7036d06560ca85090fe6099c1da8a970ba60ec413dc5af07c21ecc34d86a10e1a12541f28ee684cf1fcc0ca85090bb6281454a85d3127e57643a582a3138a154c1be837306fe0e0432888a904ce10b451b95fe84cf1c5c3c4861d0c460abc13341958bb61fcc0ca83b5152e0b7caed84b704f606da25bca972bb60ed42e984f503020764ad1869b0a5226bc53987ef1eda3d8454d8d4c85bf1fcc0ca83b5211e2a5c27a84b70fde3db47ba8f131daa299c6538843107e21149dd882b2e06353416f848e896f27541d885d30f3a06042db95a3096e1634350851d135e12842ae816d033106563f98deb09ea065454a84df27c61c54544874f0fa5137e27a87f31bd6065426f87dd1ee229c42de919289bf1fcc27a8deb032a2a5451285b711a226343ee8f7909be15642118502832b176c49f95d9036e0654548427b8306034c42e827a953711c4a694a978fde1fa47c44a958fba1fa47c64a918fd23a5c41a8d4e876b1f743f78f8a84f7034c24783b504f6499cae64a73952229cc6a24a9181be038468745298ba61a6c350885d135e14a2547c5732ced2a2e1dc83bb173d2a2650695a4950f03443c94a838caa19242354a81935e2b8253ec5090aa601eca1a43b5891e54f4069949304f60ed253dc3bf077234fa53bc2ed2cd100662d9801891db03a43f04847908e23b22cac5950b2e32a253ac5970b223282539c0dd1d1929c67bc8ed9122632aa537c2a702f529b67a68c9b12263b224eac3b10ae6143c3d989d5284125fe115897e94cf3d840598ca694c310142344a5f92262eca1cdc39b07322d5a52dcec517b1294e0c295288f6f0ec438887b693c7278c05f802c947713842758bfa94274c0c18593588bd31e7411585e882670ebc01680bd026606624b5ca1312d62de2509c34706822ec23e0c8610c421efa39ac5ed0be217bc16091c0832b065426fc16302b202f426f44b78d365464509412dac9a2002063c1af211e174c1d781810b6a031c39a92d7026604b40b684b707aa574435e82e10f921a8c4d744b7a11e174c3ce80f313c628ec1bf8a530f82394412384b694a72b84773875513fa4f3251dc7c9100256e4734416982d2059c0164a2d9d5a037c68e4a258b6e1d3c4c64a199f0a237c4664a038ae653ea4fec6a30d3a10b24f1c9e3005912de28084b72c1a12ea177c78905de1e424fcc0332ec927d6335866d085906b61e981ac93e3143c2ab49ebabfe26ea4f1c9e32995277601185112a9925e60b283ea8a073d942ed85031ead03060b18978817b02f406049d58d421caa4dec4e309da3d624cbc5090b5a5612281c503210d25e60ac802c832b1d2c0ca855892d70cec5bd490d873e156a1a4c4ff230103362db80cc839709dc75e8699100903c64868349043e28b44cb80f1257227c416389f9137a02c43ef8fdd1fda360a078c997145a2434163834901e2087c95c81cb14a61fc47ec8d7f1572397a453c0b11fd9072e95c85cf108231d44ec8aa5039627ac4bc89d513ba0f7c453917b04ee0dcc34c896a93bb25e44ee80b113ea3fb4692833b1a6d27d6777833b1e5d2776706833b1c35229e45088a3114e4eec416882b13ba02c4b2e810314063f424eec9fd1a0d27564bc8c5f13ea320c64893bb1e5126f63ef8e62936313dc1fe8464932f06cc078490d921a3e045168ca3069203c410f82c7257238b40588f69036635241e58fec921b28b4651834901e2087c16385cf257238b40588f6909ca06cc6a48fed0b92037c4ca83b711f22094400856312190d264cb89b1144a26c44cb8a3b043e03c42e787b9145a26c4163899709de277424695d107260eb41d886b314b626f41a4975b13ee211448881b314322754349940c937b0f7c1b187f119a226f472f4a5b914620b4bad8a538fe2334251dc7f11f7d28963ef87f11ff1265e10f80f113620b1c516899714a628940d989f0944b21040e587df19aa3f742ad81b31b05265e078821f058e26c451689970b52295c51280cf0562460a4ded75b2e4209124cbc99714a61f7c66a8eb71fba03844fb49979082072c5528997137a3ebc7728f27067606cc1ef97631ac126f60d989bd13ee31cc6638953187128b60da80f0940b)) (q (ReplayFast.packedGroup 6 0xc9c4b682af156e034ca9e87930c9e19cc22f845b156906560ca8cd909c70ea44c5419592f60f944bd8d890752065427180e112e623dc41580d32d4a08bc33e82af0d9209aa0cac5db197905761da87f3032a2bda09fc2b706a6057409f962f2ef25162354c5db2e9a5c5c8f6913b015603f44b44195835e1aa464881950fd2334266cc0c7127e2bde0d78cd50fde2bda66ac7ef194d2bde5f38af71ed9334e27a8e2e93170f5c0c180d32a7a5934327822f1315334665485fd1c65331e3f48f14997b27a47b74c918fd23dba249c2670b66245a1dac7f309260ed239bc73717b1124e3f98c9103121f745f584f504ce245cad285b30d162bac6c384931c963dc2651ca830ed9284e5099288992306bc57e473d8d723dc2399c7330e7a2f52603c9b51e292c662389510848716cc1218c7501a654f440f94772ea519861d48660922f5ab413346a9875a0f5c38a86a9122d2b361d68acc922f1ec40698295122d2be635c8fe8845b08b4a654acd852a2c8226ac4d52c3d2a261108af88cc30d6438d8661225a1e4c3c682bb1ff9224e4b98893167d25ee1eb86a892830f1caba46eb8b5a1baa48ac3bd0349239e54486db2251237610991cc91b70f443a6835702ae4092244c2b503ce12ac0a79746831f1224b90818e801312e4004840712f5038e1ba80e291370054008816a910f3ec48a6480d80a2103a3f0d1552732084c98647c7a8ee5c3c39643a582ee4bdc1d2470d8c9e10b20f5c5790b0207acb1d42bd86ea3eaa098c2bd026255ea371c3a3113518161e5814f0e7a49a44da45eb8a122b32172c2e511ce1a6434f870d01d220322b2c5b306a60adc99e83ad07aa1c7c2f542d78c0a237416b42e59f92239c172871d0d7e2032121cc7522f61c4c13b837506e6250434c881f085a1f1c323878883970d5c63a81ca831720b47c3818b0aca090a00cc0190d321a7c47689af0e1e236a00cc5b31d723f2400c871f0d7e1f8230bd5ad265d17ae38785eb01d2221c58c81fb0c1517ae2d989a5163224521f6c3d518ea0fb43da83750b6e03a458c842c8b6f1c1c4a043ed8bee1afc1f6435f8d321a7c48a42298d3e00620f5c9a50f91012e1d985b72b52012a0f4c471187106961cc8c06821b1ae426b84710d1e167c3ca817f0b920f1c73f9551119e23541af822704522314494889910aa22042a195872942069413c803b0c2e1b8c08681e903d617aa16bc39f05ad2cde1cf88430df6417252bc8432aee1812514c4d72b0d270e2ac8a03139e508209cc0e7138504be097813900591ffe397874d06ae25343c646fdab4a1c541ac869b14521e3237bc3d514ae15c4ae887c90d7a28a218ac509166d07be07495d0823b0e9c3ca82b5023a1bdc16786fd0ffe0c5411481ee947b141c51e4c838b8254c2639c6052aee556a0eac1d5005930e62e095d6983f0eb43004c1da8923daa60dc5a50a652dae5b584aa98330eec608c34107bd17ee244834710e217ea5d8cbb10855301e489834729312ff605b92812c3d2f8e2d08693016e587caa7854297a3103c009801113952ec654f8bb0977b1b449ba4bb18ca2237c14f4ba788da192c23249e18b4227822afc55f0c112e960c083af0bd12e7e3a58998972b1fcc64e4b398fe62ce25c9c7e9195126f64de8c9e97133c3420b8f0896d7214c49e89b496bb0d74a9a4b518fd238ca354c3a90f3a1c54ad28cdb0d361aa25a2c6bf20912d06327898a965308c45944385872e0e5470942fd870a0ddc17e4b3d971e587c5a54b3b877e0ef46b34aef8fe62bba59cc7e91ec52c36586893f161d2cde2d7960107c12cce0e38b8696630e5c1ca8b8a965f143cb134b2b8fba1fcc71a4b29879a47fa592cb41016e2d7240ac7dd1e2d1fde3fb8814960f16dcad186af160d2c8e3f987dd1aa12c863f983b4963f294c0164b1da8222c2244dd61f016e4fea26ac4d523250d9e05a8d08834350ac9dd817f08e2132420a85530ab214140a2889b06ce0682343c68708fd2c6e34786931c412c5e5a7961f17252c5658a80b3016a315258acb8916892ba66fc8b59016e2e72343c68707212ac668986b51a3d22a64548ae88adf1e542b742518c520942095c03f025516462dd859094772ac433b49f989ea28ea178c2f113f121e622988789623187433c4b0f85be4ef2586c26720810e861ca83a094f70ef453d4b0b818e03c215fc747057d2c16230888895cf1e0458248ff8c2e23fa11dc3a30475022e315808a82270cec08945918b222b9a407c80f1ad92be61d18af8869f085c1a74b098b2e17724ded61f1c51078e4de81e2960f0eb430587b29607254c7b64b018fde3a5257fc0b51c952bf63ee8caa95f71f747bc4af78bfa38c257ac7ef1ed9124e2c988271056231447b84930ace1772577c7ef1ec12bae3ee8f64846b2e9435b8c0e83c72f7426a8bde809f11f411a404b83c6013c025899c8cd3111c3344ae9975e2dcc0738c0e95cb12bc9ce4ae39756039c6054ad795ae4b1a124d23b042248a20ebc24903ae49da0dfc79b2b4616dc0df4ae182e62b2a56ed1ed01fa44ea4d4c211135115762ae8eab01be346a0dfc1bf14192b6e8e791ef041a475256bd2db041a4cda569c22f2e252b468f7913d01f24612401c0db01ae200a567c0e119dd1d7e0b2875e959b1e7476340278a12009a565c4230c92156244bc5d3112d) (q (ReplayFast.packedGroup 6 0x4cc4ea828f015111de65e803107ca1fcc27a86c9131202ac07a83af08ee362441a44778b6255a2018c031035e0f9427a85db161a03c42dd8b51076a2e4a018c3e501460b0c65e85bf0fe613d43f48031198e0f0c23b95d901e22cb44ed8c9110a2037ca07848f0e62448c35984cf0ac6229223bccbd16a21fa43f98d2480631fcc3f48ac707ca2d4427a8cbd0b7e423c39783571a92324407886b30ffe037c6c488930bba23cc47b93bb285620ac458819f099e26549e19549029211dc04092a7006115865488d14891f0f0c0a785608207037c0819545033d0dc69da8a4685271af44a689830f1906fe2dd8020826f05fc1b840a38bb62c3c29480a303b2334c2cb813701e22c2c24780d50fe613d43f788f91c6104de29485db161e028c0ec8cd30b761fcc27a87ef1b5a16bc0fe83b51c61028e2ed8b0f01ea577cad18625156e0f54051801701e1028e55b83d50bb62c3c07a95a30a520b0c3f787f309ea04dc05580a30456097c5a281be81471fcc7b685290bb62c3cad1868b160238c41498fed15de028c37541378bb62c3caef86f5133a046c2c8813711c50a4e2c980b5165d028e2ed8b0f009614a45808f6d01be0f54aef95a30c4a0ecc0c082e506be1cac89180851b9a0ac4bba80a305262b6a55bc5db161e2c043f787f3156e3a52669c7f319a927e62ed84ff13f24cd2597d6952db6265257fc863181515864848561114907161cf82c3038a387494d82d284430884b0f8b2f107e071c9dd908d170129d607096e091eb1e443c9862d103d078e29d81e311e913567468c6d1bfe135474548f594ea28bc2ee88f511ee20b44158cd3137a316c57f8c9c959b2e845668b6092c7322c78589631e191e661ca87989b7b0e7c05b8693031d36e634f8699135d27162c987dd0d26150c7b842c185460df416083730e9627144e18a030e221eca69cc7f31a71007e00f81c706c62cba169c2d320e90fae493831685bf1fcc53a87e907aa16ec29d8cbd1a723244b7a835909c2177447993bb165a1cbc3a683eb0d7a03a40a296e713ea0b7a0f7c3d5064e3ac4b7a96550c5e07ba6d6c5970042238a26ac59709a936a65f18e149b072f8c67f4d8180423dda4a0c86318c5243e65585970b76464c53841398272243c4a04489867a12225a8c7f316a1331e3f98cc697271fcc5c94489878e12221f3c3e72a7935fe62d8c7d038e311a4dcc9531d1d23963f48f5491c71fbc7ba44f182ae45ca16fcc9105be11d427887e90a8316ec29d8f55082e35fc2b185610a82238c472940f10aa13244dc8b2c9aff16ec45285dd078623cc78a942b282e1cbc2a086b31aeb15ac2644d398fd23b5a249c4930de12c864898fbc8e7b1adc39e4017a7ae1af400b46eb87860ef478945ad8b5a1baa097c353025d124e2498b20922f245c590414b873e052a5fec3bd003d2cbe1d18bfc837f0ebc0df48478afa211a50ec5a514392ac65908ffe92ff0ef469c41eb86f207aa31fc18312fd0b063a28b2e822f045c160422d817e08b20ebc03303ad00c6018863e837f06040df48478aea211a4eec18513b91f963f28ab08e334bc49b8924b24f101d603a87189adb33b40a78db49ac305dc4ce46ff9fae1bfc77b4d499a4a353a59ed5e7167934e61e583c71d3134de3f48f768263055c09844db816e2e321b8c2b506e212aa0cac4db032934967b788631d2d13c627884e11e9516b60c385ac9a3f0efc6b94cd399a638ac4898e0699a7587c6698f5b02463b2a295c143030a14aa251c4a32c7126f64de8f589a37253406945ad8b5a163423d86ea9a072ba46024cef81a65a9433e8276966f1ad411a433f816e0ad419f8b3685af0ad416b4a2f8b7628ba16bc33f05ad32fe3738cbe965321bc0db49db9efe053c78a4979826a0eac0c082b7079a33bc6d4491b93b62f1a44fc75312f10d9e1b3889f1a051c6648e88130c9a11aa097c2b70f520bf409746759b5a19d217ec1871651056e38596f306b20f4ca2c815b02da0bf415895f88e171c2c38c48ff91fe246c0954b3d967a2f7268bc3a327f63e1a689c91d218108a62f685ef04512c269d786c0876b0ed45844d098d1e150a38cc71901d2034a683c43f27092b7656e933499eb15ccac64cefa3c20d52675c29f0536191c4054cd9a51214f49bf4cd38746165c0c64cd1a6f214f493c4cbd8fe611d2581c7ef1c612c063f987ef1a991f9635c87e495ef039c06e8c0c959b039c5ef4ab7956e2c0c5774ab7a57238c44318f6c956b039c08649e990c62f7a354c6a90fe639c24c5c3c3029e2292354c7e9027e176c0db86a910de1fcc74b498786a605943b083330cb21562354c7f31601140e5398ba0827f04fc3f98e710a061f7474c45039602140c4bd86c88a072c045d081af18da140c74585931bfe0e8c49f82ad01e2334c2dd80d50d51140e28184c50d931fa474b4503959a140a1dad4112bd9090e2eb8183048504fe09f87f317660ed409f87f30de254f43f985db09c65bcc3a189e91dae0ec436443b5827e1fcc1da8bb28de31f7476c43b5827e1fcc0d783b485831bc41604969816602c470546c98bae0f5c2fec79d03065a94117898689c71fbc76a43b59c0e31f42fe8ecc832b105c9bf415d87ce4944b4e413f82ba1fcc1da8cd909c604fc4bd83e4827f0654464813f101213d40ca813d19b2176c27183590e36) (ReplayFast.packedGroup 6 0x6fa092c02103de3b0c01081af019a0492119c4e5016a1a4c2cc854312a2232c1b78877048907be01080eb00422f940e3c021038d021e0108086838f1fc461041af835e071a047c435011d071e0f787eb038d03d639980f483df06d40df41e380422f920e3c1c7036a008476141c7838e06d401080eb1751071e0da8021038e03ac5b641c7838e075601080ea838f0084604895310c62ffc95c8b96838b303c2798f9e837f00840758be483332ccc5ce41958d6e1ad4746418192263d6a0adc64516c104be1d4835305fa04bc15b94d90f520752063c3d72de60ec437b953d0e86031a09fc56116d104d65b8804b1a3900c654b8030823b29cc56640c78bae17f2054c3c102390216516804b81c203746b840218bb6008402582671562021443787f30de102163f98021026a012c591813f07a6099c3cd85db15621bc448b87152b4a15c42ba8359010a336c31f822b03da5cbc15d81ad129228244b0825f015102160258afd0042124c57580850166165c5958b3d108a231c4e240858302012e3f981350042012c04280c703b221bc69040c7809604d40d78474810b04d42ed8b0f03b22c02025c0c70332012c0ad8195098a569434580850dee38a471383a1052502160ad8199018e008409f8084832b06fc0adc04b018e04d40108d3908ea2d440c1813f2a7a034c385885d06b22a1a025c199018e04d401085db0472012c27a81c5098a033c0ca8b95186202d409f80d302b60a3c1a441958096031c0e295a50d16066401085db15121aa40ca81b6838b012c0dfc0c7026a00846908195027d012e0cc81350bb611d45c98b0d009603c20ccc0c7026a176c1f281c516c2449c5a584c5119256944bd893f02fa2f745f0868b171e033c0788a2f09d613fc5ef80b720562c62063c1350042176c2948b0f018e2c0466983ad027e034c14a86bd0d7e2bbc30580b30f621a2c1498af4826b1fcc01081350de2176c558826710de526a0c0c7dd17d504d609a84f50302066c2ed83e51652071209ac7f3037e06040cd85db165206640df8135030215a485281c72bb225e411980f0838f008441a86a8837f1fcc0108d39033206040cd8085019a42920ccc13503020f940e2886f0dfa06fa09ac7f3038e060426283e50042078c1d585b5026a066405589890d5257640f7897901e23624119c98b198d078e0e3819b030213141f28021172616540f18b51161620d435481ef05bd078e0e38181098a0f9401080b113121aa4aec81e301e1071e0c0819b004234e41f681c50fe602120e2c0210fe62eca0c0c52909ea1fcc0e28aef0b26176c5878021018e14a40cd90a50302577cad181350e3e26740e38b0304be094c41a86a907aa217482441c78bb62c3c01080c72bbe1c3cad1818115de0eb4294823909822c1c0d386af0d5208cc9eb8763224507163f985db161e008406383ad0b661ecc3878229257214a42df8b03076a334c09a899d0156262435480190aca03a407891230e62123c3f78f12818f1fcc271404b89ea078a010c02104ce1fcc3ee804b1656031c50385bb17d6176c5588a0515f64ae457584ed038a32acad1868b2bbe1bd42c8811b133a02ac1b841c5963a244a025c7dd0fe600846e8802100962c8c0d781c700421fcc3ee8beb09ea012c591839d0bb62ac413382c315fa165c05888f9031e071406a868b1d3209dc1e9890f0baa03c2025c2c30472008413390a50096568caef87f30fba2fac27a85db15620ac46e881c7258e0fa41ab8d610f0e12b4b9689ef0d5e204a1f4c0210fe61f745f584f5058608e413390a5009637440e392c70562176c55895df0dea573c19e881509fe568caef862507661a643da84ad100a26743c8816d075f193419943a18d2a389a1b8cf711eca0a4e2c99573129e25ca13ed7032ea23c5a121c0b112f908de19d879883c716ec1da41c58b2e443caf340f58e6e30a2051c357100a1e42018caf7175900860518031004203d40cac6f707da54f4069874301d2034438881951e7227e207ac0a30062008406680f4837f1fcc099cbdf171e2d2c5f18bdc80431fcc01880a3058604cc0104195a8b205560b987928267021449f80f12de607641eb80d32a7a175c0c1879d2d4a33bc34280bd02660ec43018155046d04ce2dd81e309a902f606996a50d0654f43a4944d19de24fc2eb81830f3a16cc12187af1242405a042c5db09ea29cc07981b7010a0abc8f54085ab460ecc27f85012d5e1ed46b087490cd61e42010c03101462e845ef85bd09c202145b081d919de2d2c893802117c102164a9886317ba4ae45c7403187ca028c2ed8031018e2c2c2dd80852a7a034cb7987490e8606bc5c98597017a03a41f380d10fe613d43f48c9102663c5468d82b505260ce40bc81c5037e065423588e4837f13fc28089fd2ce102f60188085035e2e4c1d08b0b0b760f943f984f50fd202f4099c5971b0102f605186c90b2e021406986b32a7a1d240188b0b0b760f942ed96a5289a324434180e107d22ce47ef80ab06e102160188b0b0b76031c1f280a3058632f423b87f309ea1fa464880bd174a021408b8b2d13b64eec47985dd0a8215a46c483fd2ba902f623b87f30fd20f9427a80a3197a00c458580c7172616540df8d370ffe331c4ed83c3114902161d7818104560f5439795b10e9a0d5c46d808504fa15c42be80e9017a)))) (q (q (ReplayFast.packedGroup 6 0x1f7c61447378fe21f5c5f54733816602d4089472f8d3e28e2395c04728791c56657840d008e05ea385c2af26691bf63eb8d508de31f7c6c746c98fd6314235fc7d11ec91ade3388ba70ced1aa63f58fca855306bc1548df68d2b1f9434a8da10d6e37a234ac0e70d6a369a344c689223a477c10591d28d131a2488b820d22291a2610c88dc8d0b4ae4121466d887a454a322d2c70d12222c897463f8892341a30bc07f13c5182e3ce82428bfb2be476045dd8fbe337a2edd5071b81175eaff851c8bab1f7c67045bfa5f64c4c29e925c87c70dccbb44301aa360c0431383e28b7b1e341ee87928b771fc43f58d8a8b6b1f8c7b045b38fc635320cac1950e7a3a622d8c3532c490e2e1c5874086ff0ee4608422f95be05b4500412d8b9e0dfc115822f025a54ea11dc42b2ace19444cc414b86760ad40a5859d047608da1d7c357131a1edc2fb8751075e028a2d7c5a915b1165e3f587f11f5113d63ef87f11d7d138e27b8a628227044c61781b309e9044e62d81130fe2318a089c4e318ca316c27a884118ae1f7c6338aa518b20cec0128c5f2bb20b0462a82ad028a05cc851811289c71fac62d44c5898a15945f184e28b2b13bc3b8423f86c608fa2c9c3c701ba185cb93459182522c222b4cae9016233121c4c38900660be226ac1d50fbe13521f1c05108250aee15d83592e650f8622f80470821080e32c8202832714242d4879b0b9a25141f083150b1a19fc1f189af0326266432894ba804300845e9456580422ffa2b0c0211e3915060108d768a7f00847b9452980423d4227fc021172d13d60108c6089db008465944eb80422d4a271c021181113860108c2289ab008461244c180423e9a257c0211f4512b60108bf2892748ec914820d24450f7e1ef92b2891f2c3cae9824287bf4d8410692e884cf099c76a406b80d65b22154c7eb1b9909e63ef8f4c84a71fac3f88cdc8487094c0f7c7e303dd0886115956f27d9083e2e087bd127224ec47d940f1aea14fa100c555296a155a09cc5c90271079e3ad9662834f1874a5541338fa2353a070c79f0f4210b200fc1b3003d012e5c287eb16f9007e025801f154a19ac33683e504022764070410d8fd63ed2070c3e5154a043407081331702254c5ad413382662dc43f58b6082672a9407080f30266079c15791d50062039c3f58bde8267256c5eb8ab5179904361f28bad0fd62e82070c0f316fe2f2c5fd8b6503ce039c15791d48097007c552866b0cda0f9410089d9108211d457881a70552033c0ee846102662cc44b58a8b07be228445193bb105a3464025897501c2423458a8ba281c32c5c5fd404b96f22d0c5bf8b7504422dda00fcaa50cd619b41f2820113b2007c025884108ea16a457881a70562033c0ee846101c229cc07991cf22c6425c1218d7e81c354f4069878128961eba025c01f154a19ac33683e504022764025810d036254f449f80d30f02087c35994ab055e083c0708dc32d8a3d8a070c48f01c21704441827911aa311c440887c891f3dbc6e2868f03ce4b8213cc0b30b4203842e08883119e235446288812d2a1a3c13c81e71b9d083e1578e8b1d2e1a3c9a0410d821a007c552866b0cda0f9410089d90b9e03cc1578d9d14e63a2c74b91d509de1a3c8f591f108c2512c88c87c5041e1e148f2410d8096007c552866b0cda0f94100810d01e60abc6748a732dc104360da804b003e2a94335866d07ca08044ec80f301ba0abc8ea81e71b86373c6e28c47074e1ae42cd404b803e19b41f28aa513b2012c0d88f151a5e29fc73c8db31e1603740868f0c809719b400f83e5154a39e400f89d900962a942478f25191e34cc79a84ef0d1e2782247caa501c23c546978a7f1b660434785404b954a24fc069821f0d663c546458f0d074e17044b1401f954a27643f5801f091e012c7968493192e27dc0708f34892727645528f2d036234f44a98f348097123c00f87eb0cda0f941578aa50cd608044ec8493036203cc02591d503ce377c67c89531bcd124e247801f0fd627642498c511bbe27dc0708de68927123c00f866d07ca0abc552866b040227640f397092c622664a9d953d06e60dfc24994ab06b22aea249c0cf22f20d9c06e81a923a9123e33683e5055e2a94335820113b2210423a8af1034e07742308d27019e460c23bc243188202d46254243816202cc6ca401f8fd619b41f28aa513b219ac1218d9b1d0e39f44208475034e39bc6fe801f18d5090e0da8242834f173c23a95df034e1e043e242438cda0f943f582af13b219ac23b884108ea07741218d9f1b22310c5f18da08487033c1dc8341048631c46348c55162a25f2121c39907be228c41695351cea090c70044778772369463c8ea506823fba1f2c3e507d111d62d4898c87d30f54a9d43e594a2574a1e9c02117ca2f4c19d8bbe876b0dcca7643ab8b8205f42838959102215ba1b8c713290609da1b7c42b2ace192c3c8434982f21e4a17ec89713561d7a16fcae50dea1dcc257939e851f129ca8e41bf910e06fc9c7844526e106fe2248e6681d700840df80eb051d0a4e0108be50fbe3092147c7eb1845099e3f58f0483f30f340fc946b0f5104960da812484a7094c3f587d11f15094e80187df1f11091612287cf0fb6373a122cdfb0fce37420d7c7e3035d07be3eb87f11f1906be3f88dce824b06fc3f581250fbe) (ReplayFast.packedGroup 6 0x1ad45c34597967e02f20b4c6f30eb246e4123847b02d115a68f7913d01fa4cda0e0c65900fa0702275c5691c99138627084ea8ac3370c6748dd10cbe371211acb37046a1ae45d745298aba2b8c5b744e79b8e311c0918daa898b2b2caf444c18d6e06fe0df846d017912be6a687df1b1912b627380bc88ab1fc42ee44178b52021a1e9c03310c2545424b8cf285c3227c18c429b8fea524414d4279882e02f2122c45503fd03d607a82c683c7091469541d5aa563e620e3c46b0c7e02f20dbc07b24a1062e6f880bc829307540104087810e00860928020817b02f40db8f4f03163d540a48f57286e0a8c1e941b783c602f40db84ad038e062c7aa85a3074e54d40598845118e34247a541ed83da04ba0dbc0bd03163d5429481491eae06dc55283d2836f06dc05e8f491e96170429485a702923d5c2e781b329a22f6c6a084d3286e12ac1e1814f01be1f2440088510e621acca0784cf0ad624220f1c0bd17b506762838c82831702f429481491eae26b405e852902923d5c25681c7033a062c0f18ec904f23d343f68a3d036e423c7a74279817a14a425780bd0a5205247ab85cf286e200435992b91c4a2f6c25681c701623d2c2f996f905c23a220f1c0bd1e9614a40a48f572572389460f83d507ae3a244318d40829302f43e88f55029209e2013c5cd0a121bbc8f38026829302f429481e317b612b40e395931c4a08bc05881b30292072c6a081b72df23d2a0f1c0bd0a52078c257c1b31a81078e05e8bdb033612bc42681e31e9512be13c84ad017a20b4536852910821f447aa4473816632121e9c7e303150a4e1e1855a83c702f46268d40819b14248a140bd8fbe13043f8818b019a0a4c05e40cd819a02f40da87eb0fe23a7c0ce818a819b02f40da81e3077a03340e387eb098a02c41e98fed1f390f4e23984af07a513163f5847307a62fdc257c3ed0fe2062a1e9c7eb08e60f540f180cd017a12bc1e98bf714aa071c5f18bee895f1fac05e8473019a08e41ea81e3077a2fb47c98a55098a3fb47c744738fbe13020f1c7df03c602f40d98d5c86c7352c1b186e285c30b940db41e3817a06cc1ea80bd019a35543f887eb0316356c1f68a551aa62f8c0e340cd8fbe11cc0668d5d07aa078a066c4af0fbe033417087eb0ac24ae47d642e187aa02f40668991095e1fac2cb85db1f3a2a941f29751036e1a8c9dd82e111424f541bf8dd6819b0ef425787df1c8638e43f887eb1fda062c72083ed019a13122edc3d31f2515960bb8534895f1f7c5fc8473017a173c1ea87c90e62078c2b287f10fd6062c72088412bb22a9470484af1c7515963f580bd07aa26445fb44af9e0e06da0f1c0bd1a0226440f144ad836a02f2239c1b3017909e63eb818b84f211cc6ac818b1ea511ce6ac8bf51f363d4c1de84af036a071c2398fa92572229c71f44738fd63d4a13cc1b3095d062e2568bf4829306d43ef81b31a82071c2d4884117b63b247a48f4f079e16840a4883f05aa4eec0db963f028a37041d78dbd1c4905260e3839f031605f42d485c509821e5c13c82772b260dc4345850509fe131426987df15323d247128bdb0b42543c6de961f11f21654239883f01b60a0401a93bb0ff60524b1f44c1898206cc7ab8d5d024a2fe40e383bd0ac23e7c7f687eb01623eb495c8e428ac30f4c7ca44ff8ae64912276c5cd128513ae5a38733190113864b4964a86cf0d9c5928b6489ab2f8417d8bb2898b1d3462e43d3877a066c3f58125038e0e64bad882d098a1f7c45181d507a616a4b56818b1dc6383c6ec44c58fe212b61de8f91095a071c1cc855b1f3512b60da84ae87a73e4c6ad8bf70ab63e72149c1b5033a4f5455281b703660a4c3f58f9c8527078c84693bb11420dfc2ed41e38fd6356a0cec1c7031721045788aa5036e06cc0c584ad1ce634447448237004a228c078882d0326244c74d418b8366173c0c594371a822f6c400899105461acc712859301e1062e0d9884103162ed469180dd13ee3b6c95c8edd10c638220c5c1b3154a06dc19d8799114620b4489818b16c62fc4012822f01e1062e55281b706761e64451882d122622849dd83c10366062c0f1802501ba067407841e39aae564c68041c789da071c65b85a903c632d44208c7f052630cc64d8b4d077a0f4c65c8aa529a206dc256833b0f32009463788a1196203749dd819d833a0b02256c3ed09f90f4e3ef8c9a852706cc27641e38fe2326a0e3c7eb193506de78481b70fd63c820dbc1b70fbe3c8a0dbc1c71c2e1fc478f81b71cf60fb40668f19191a2f8c78d41b7838e385c0db8d3110c63c6a0e3c1b71a6215843f88f1f17924ae423a8cdb1e3213bc3ef8f230b9e0f943a48e7b092a3c6a0dbc1b30ac103ae20789190819031e93886dd0db64d2205ec1d5095900860f181c7004206dc0f184d501d625ec0634021836e0084b7982928043131401084ff036e13ac0f183d307721fac27082931a9615941f680bc898b13ac27f81e30fd613142704771922624bc18b439580ee4942053c0a70721062e0be83950162062a336c125036d18fe53c863f0cda452a2b4c2390ad2340a3a6c2390e9a2e440588cac8c171e6c30547638ebe29923a1c7430fd61f7c615473d8e6e1cf45f343a18e660e840588c9c8ebf275c028914e8ea31b5c36891608e9b1ccc5c8474397d21d063e88bea8e7b)) (q (ReplayFast.packedGroup 6 0x1ffc99648f791ca1a3c3f585b491e71534ab348e5984e1fc45f448e393320fa4b87480d901a14943e4c5ed0f92006c45748dd9fca1fac7b648db87ba0bb2458d0e5089243a2452d08f0485227e3f18be8912f1f7c7f34893a2aa10fc9c346f18fd61bc2099c1331aa1222e3ef8cfa8e3b1a7c20387730e3a285431846fd9c22232472d44af895e1fc437e48878d263b2a441d4c32ace0b6243ed1e900ad21de9cc938708824552437c5cd123a28c47af485da2aa211e9b98447273121063f88fe4814f029c2c64835a2aa4dcc21d9386905711149b946a98fe21aa23e4c5ef080e11fa3a2c7450f911c568478675029216a412146758ea605945014087810e16942b981650ae2155c2f085a706a61c5441581bf0aaa19d446f8dbe8ceb0d4c3a98987056e0dcc33a482b810e0594343481b81da0d6a0aec97102b920563738fc49023125c29248058e5e494a400cc1d2bcd1ffe89d843b264d1fee99f932708724cb23f9c37328cd1fbe0bc81be8cf719ec47e47e99036023a3f2c4a90ef11f76aa784728fb733649cb47d3a422471429e9200803f007c23547cf8d1611ca3e3c44723290a4e6e28c4719d2373c6d98dc3074e0a4a3dbcf6d01be35323dad203240210f490447b3a3fa480421c92088f63467c8ca8439232d1e868a78e8318351c7e050871e809b013425392668f3f0fa465f95d28f33141c4ab475185e2050a3a0c6b305dd1cfe13c8f3a8e3f126c23f470d92be052237dc6ef02911be60a486ef0b9a506c190459f8b9a33ca2a0c14909fe3d7a26fc2c506261cfa26ac01108210fbe3eb87f11ec90fb694586db25310e5e36a86dd0db64eb21a6c5c90a0e053c13c894b20010d061f7938a827f351c3ef8d7d0ea215042e7813f1a0a33c45b489910bea0f540d48d35144e35a468a82af14e904fe5b48cf11a8e15040da8c370fbe35f41a0813f011227646af869306c504fe11c8d47072e0ac45b48541036a30dc05887df1afa173c67883410fd635ec1a68595221a357c3f88f3f1af20fb492f813f02690d365b48541036a30dc04081790b2a45f46af82c922890d062a08341069a34d45528d7883db0f340f643b3829e47ec60c433f80420cfc5f485cf0e810cfe1af8021067e2f841d985cd058e2f7c2e78beb0ba22d8435a8b6b03962f1a1d9c35f17ba00845ef85cf09ae1d0c19f8be1076600845ef85710af61c4caf1917b2b2609dc2978c1b16960e4c5c7868b07e2046c05b95572b0d0ece2cf85a117d2578c5a5435f8042173c39e433f804217341638515024a2d2c2e88b610b9e2fac1e58bdf0b721ad45b58bc706ae0cfc49b87bd0e861cc4268878d0dea135219fc0210b9e04945a58743105a134452f42d78dce1c3214ac02105ae03c419f8bdd06be0a54474891b16c10d7e16b80f10df214541d983ad09aa2d2a19fc2d701e20cfc1d983ad07622d2c5d98c73171d0cfe01082d701e2141c30088e907ae2f1c5208b6085af008416b81b5169504e609c8bde85af00848478bc705ae16a428a876f067e0d7c3738db900521c7c3e9435f80420cfc95c8b8f2a7a0fa45b089e917410cfe0108bdd067e54f41f484de867f00848478bc705ae16a428a876f0dce0d7c01494210e3e0ec45d9833f171d0d7e373875b00421eac506848d171e09045d042d7804216a42e787af0b5a577c3d98bb316960dcc1d887c9171e0b5c078908f1b722f1c19f8bdc85af00842d487b307622e3c2e783730f92577c5a585ad17661ebc52b82d7016e2f1c1af8bdc8df31bd437d86f9176616b45f447738d3e18b43d74605856a18121f7c3ef27551d463f58d7a8e9b30c40598d428e97061c0c283f48e8b2d0440046878ae6280ca598f5e89b31fac5ab41018166037c26c8101104a209c9dd882d0cdb2d74b53460f8b4a183a333c3a904d51136381917306b510d6668936a87f310d41fc43f7886a0fda20fc435083d02f622680bc8cc7199c05e4447888e02f2044c0890179137626e80bc89e713cc05e4445888a02f2221c4430179110622080bc887f10fc05e443d887a02f221dc43b017910e621c80bc886f10dc05e441b883602f220cc4190179112622480bc8baf198c05e41038b92040a13ecc4d04f904de1e1813685a70e7c16944eb8d0e4e1214dcae909d502ee05d829a87170e341c5423b81da08ea2e9c58b108d091632582448b5f152c522438986f60e221f0c62107c116b62d7808683cf174c0f341eb870207aa2b3cc1f010d105e20b8eb889a3210404341a18b920682087c1b9021d063e1ce818e83af09540eb44cd81c22612160c621101904d615691ec806300c409a42a397661fac5e140ed899a57645cf80ed003e5c3ca4440ed899a1d2c3c48791054657645cf80ed0f8e05cc16042a3899a0a8c1c095d9173e174c3a585a5150a1424b8785d6899b24fc33642ef89a2159c26640ed81da021a176d4350a122aa2076c74b01da0bbc00f8b9f0c8e5764a4340ed85460dcc1be80ed05460dcc1be8b9f0e960bb4b3e8791003e5222176c2ed0f12007ca9b4029a84200a43d741598a1229f4a1a81590b591b8e00f81488d6f1d144f84687a51e14f49cf431f8d0e1adc366831f22ba03e48d346b7a2be485407c91a88d0f1d4436886d7242e03e48d5463f8d0e16322f9c469038e13dc87145dd8bba2b3c67145dd81ba037c6d045db9702) (q (ReplayFast.packedGroup 6 0x19d4491868901da04946c38f172df23dc2491c0ed0b9a2564437c1b302651c3632f8f6e8d1303b42e689590e8519fe2178540880b1424491430182e2173451085e2841b191434480fb01fa444c884820d221503362e680cd0333169c2f141658b9a30d2066c17302ee05e42e680cd12b203b43e5835715aa13fc276886f0f0a06fca8d878a819b17344ac81790b9a059433b8199037e293448480cc82cb2a8c0b98179036626140df81c70c4e109407086a70cfe05941a9891d0602242438684052c9e1532180c6ad0752189c3538681295641fc20996dd06023e0c4ef82ae82cb05e44c281bf0c4e52ac247816506b52616551944e9307173c441497ba7364e4c21e938892f3187c068878c92eb4cb499a8437264d05260a4936d26d610f49b8414982924dfc21c938e829310dc2219384813f027c0a441e383c60522497c92f02912486490814890df21bc0a448e391c605224b9d42302911e7e3cf814892e3491c0a4401f803e05224b4cf5f0291248e49181488b3f167c0a447a18f4205220e0c1c1029117ce2f9814892c750940a445d98bb205224b0cc1b0291257eac4814885930b240a444ff89fe0522075c0eb02911d8e3b1814889db13b40a4495592aa052211dc23b029108be117814892bb3be40a4419383260522271c4e3029104b6096814892b729540a4495994c605221f2c3e5029111d623a814887d30fa40a44951932205224a7c9d90291252e4cc814891d323a40a4448d891a05223b5c76b029124fea6881489163494c0a448a5943a0522403d53b02912016ae981488f97267c0a447c19b5e05223b0caa502911d7e54281488c0318040a4474793ae0522393caf102911c8e8a781488e2b45b40a446ff987a0522379d66102911bbeac581488beb17d40a446c3a4de0522343d3ff029119be3e5814886130c240a44127824e05222e6c5cd0291173e2e781488ba317440a441b38366052227bc4f70291178e2f181488bc317840a445df8bbe05222d5c5ab029116a62d481488b4f169c0a4460fa64e111c89d45d3a9221fd414f45a59f7205222b9c497095115862f68410882f0ea453b84168aaf02dc5a54555900e51b229fc017048501ae035925e895b01c492844698ac22df2099c6f1026510c627984ad0041062e234818a8017002c218818a8a2326844f290188a0326c40a4401787aa005a225d2ad12ba082410a912a874b1d1c9e54383837e54ac0af4351a27610fc9964319aaa60d44b5481c685ef1c8c16b42f580ee1ff2052cddf1bce197c6fd409f814a027c18441b19ece14fc5f083b10b524ae4a108f5b0d160bdc09f81fd1ef206c46508473119621241e782f51d9d06c629f92b905ee06c409f42f79eb614fc1d882f71ef212344dc42f797c2197c7ad41b585ee06d217ac4d105e906d65f0813f079614fc0da8ca101623fb47b342f7836614fa17ac7d71ee9078e2888f5e82cb0c6445240879ec61f7c7e7402785ee0bd4280908f05ea021c50c816512be491c3af89d711be52cc01390110d86494c0f184970c16167a0f1c8df13ae1d8c3e081e285ef059450c808705ea140417b8179157a0e0a191d377271610e49ce42f785ee0bd42f08125010e28640b283a508960c8c8478383115e1d84071958904850e0e84786f30ab21d841c1432386465d3a225c5cd02ca05ec22585551ebe062c2c18585127d155646f8ac5115d112e50c8676874b423c0438a190b5a090a17bd08f05ea021c3798a190cee0bdc0c58429070713f4402824285ef286c929824285eb05242e687150bc50af637f8fe8833322c480940878292423c50c81650b9a021c0cc85a50dde50d4ab887590ec2237c4578011004e05ec09e82bd05ea1c9cbb087bf03c50bd6a10872f09f9009e28485cd02ca50d42d28353074a05dc013860e8333021c50c816505ea0d4ca8c95f1283a06d40cc85590a9e062a0ccc6b10b5257c4a0e95190b9a237c457801129fe06642ab80e30a1e112ca104199915e0c0c46f85a9211e131c1d88f3f05624ab40af971716f206643ef8b7c85eb021c8478a1902ca05ec0da94c90aaa062c0df88df0bc20ccc3b088af054e0bd417b92270f7e0e041c1854d0ba6078a2aac5550ae62c442ac45738c3e192c33745558b9a155446f863506660a9ca118ae68aab187c2ac85550eb22b9c2b98028810f021c0b285cd02f22af42aa85830ab21d843ac92470d0e28644a5872f284200a41ba83730c560cb4a3f9408929705942e6868709fa178a043c16502f22af49238a190d6205941a98abd0ab21d6404389870b9a178c50c84fd12961cbca11494b94ba090a4a4cbe3173900865ee894b00422edc268894e804300843f88bdc80432f74600894916ca00844a88c05154a03b45e58957804a0b1a4a8c7df17b9253e3f58c0292971fc46004945928a2e3a4a4c1b3004125163f88b988abb1ccc72280b11975136e26d8b48810b02142ae494386063b9c54f493f8e5614aa31fc7eb1e8d149e13c93848223149c08840a7814e18fa49cc49700a214946cb492f8b4e529a490c6470cee19ccaaa80d111c5246e9b9939908724e1a48ccf050fe23b5a443c8871c0d245e898843b25f5243e3d288411edd0fee02083fa8fcf45049aa843b26ad021604287e714e519067a287eb1e25137e32084de921316940a448fda6da453421d937e8fff) (ReplayFast.packedGroup 6 0x9c0b7810900be054c41e886905c203645e693e71a66035c17e40d9a7ce0bf406c80e516bd0bf68fc924b241105be919816f05c319dc51d8979153505be91d82490efe36ec076816e825701940dd804f040605c40bc81750a76115c23081e307ea026c02f9233246e48ec321841f2876492a02fc03f1301013e001820302e205e40ba81b30a760334027830102564e4498192392512284c02f861500ca5b8c24382fc82570c0402780cd0006080c0b881750a7604ac17086d5247e4a4c9d080650c2a121417e430d8ff221940fb42fd807e0424a3283f68257013c066800302560b8698686cf261d04ae027817102f204ac9b2830b252504ae0bc8171019a04aa0b3c4e5004104ae095830b0d9e4d8a095c6cf252101ae6c2830b061a4a5a02fd303272648e49448a132406019431e810904ea1f640a9404f82e219fc4c280cd0006080c0bc804f113e16a4035898b00be1214354405fa61a4d8c02f939880d74c0c9ac938f00bf0844154400d8b9a0032027c0cd02e203b402785a70bb216443a78246809f013c2e6895901da03340929645090e021a027c0ed27ee17344ac8003119a0334101817102f206cc49184c50d8211f42ec805f00d6008405282b12c86013c56140a595664c641888db480d7121c0359203090a482a02fc0cd0bb203b436393f70b9a256446681b301aa27b43a1804f809e2acc98c9335062213946db404fa9ce021c277939114262ab434780a519cd000e0ba817102f201bc68980270006013c2a08459080a173402f80ed0d6e1d4c17089590f1e4fdc396405fa35e17342f1908f0b524fdc29f404f80de000c8d7865302ea05c46898027080a05e42f0846105fa48ac9fc812927ee00a429f400382ea05c46898167004e0fd404d874b060a080c0bc853b000648fc9b29293007e042402784570ab24e2432b80670255013e29d80cd27264e8430a848507ee22ac41b815300be019c906938908b2263a001c1711a26009c001845911c205c468980270006115c02784ec82174a1436986cf2731013e0ba81711a26059c01383f50006115c066804f0cb2116420281790eb210b4085879b00660e243588630821705c468983250006009c22b80cd02ea059c1fa87cd079a11643a585cd131e042c006c5750bc5000e0b88d1302ea059c01383f50e96025c1828203080a05e4092853b0ab225a47c2873129aa195c19483250eb214142c185850216003400193572466019c31d85e78212147ea18841e821708c44f6946305410036143926c800708c41c8809b0006017c0339201050e4cb2001c305025648dc31d841f117222eca0f88591076054c00680030216179c911861b23620fe424085990d96490428f949511ae1894372867b24791b2e91186f5059a0bfc0e98239019e13848b545e7938e43c491d86cb247904ae01f810902a620e441d88310ff222ec09585e70372107c96086912715080e0b8817902ea14ec9aa9279246a04244ce87191a26009c101936b1322019c9ba81530c7620ec45d841e9323267c38c420382e21c6468980271322116422b94df04060334063471982e205e49aa899d02ea48d493c81090a764bc40328153107a20ec43488bb0e3210bc93c80650a7615649b58643083e28ea4ced279060a0c2c68992f09323434c0ba923502e249e40bc9355219e14ec4c885e108ae009c4968841123a4af42a692f10412502c9bc4991932203349b693750d9e4dca4c8d1fd1322010c4ce80cd26da4dcc4d094e30db24dc24d0c1710a8126760ba923502e249e40bc93550a76441c2ac899d26d5267e19a9326932305c48ca899126da26ac2ac919513224db44d5936b02ea48d40b8927902f24d5429d899da64e0cd43d6937125e226661088d6a9323134c07d80cd0972121c010498f8406031a4c3c0c9019e02842ec4689877a57aa043c689010d248e009801b0131227e2e685e29083160c49146bfa33e1dfc8c845b58b6a3d8a344c7eb0d7d154e4c78db709ca2dea183c6890aa60c1c0b985408e8f13946a2470d8fbe2e1a2a9d4510b9a13fc2a9468982da150233ac5cd080a1d1c0b6813d110a50d216fc5a7030e4faa066c5cd033219d42e680cd0df61c32066c8410d1219d4066861d05be227c4c3872707dd261e3f18f62913f19d43448841019a187416f89870e7a1c9c44f49878cea1a2442080cd0c3a0b7c4c3895d0fc63dba4c3c68b0d1219b40928841019a187432f89531956005c636466d88e6230c46593bb109219b216fcf6117ce3db432f89531f163a54393853e819b21044c586890cea033409282df250602044c3498b931600842728f58931713bc26b8bde930f3d845f38ca702023db216fc5cd0cea1bec38688410d1203340df81c70c4e104c20a872b028a154416f8f6117ce2a347b648418d1219d4092898712ba1aa412983bd0732156c3f5884093131f7c7e649878cea1cf433a87270fbb1fac47246898cea06cc3448b6f0fe22d82344c9850d1206cc3458125130e354461f8d671ae61f74bad49878cea06cc39385bb8b7616ce2d98d4e930b17340cc49238b9a52cc82d470d92b241fa344c1b30b9a25643dc81328ceb06cc2e6895901da04cc33a868901da17344ac81250e1a33847c683bd07323fa42ad81991f9d1c3633a86890b9a25642f185a70fbe1c347b146758fa21fac2e685e30b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x74416188d088fb121c2f1847d2e6d121e1f8882b22a911f62d585a71ba5102e31a805707e2102c2d585a70bc200846e98486881718d489085cd0c96542c02b83f10cee08ec2f184fd01d612f402c8742819322a43e8803080b3004400d95a32572032202bc0572732102c02c8057098a43b489086350022365c2cf84970df5102e02b937b0c96542c93e91210a7611f446f92f500b2169c26290ed0cee1dbc075854d274a19cc311921b257e1b8410584de81d7173435b8479048e0344216405980ae131423e90ed00b220ac27e936e80b329ac2e6805901d6004c00888af139617b420584a90ec5131687d90d70c4221fa23ec05722924574310864b08fa41f4207447d8b4e188480d90ed224218d42e680110822167c24b85e280af015c8aa43138b4e125c479405780ae11f202cc80d195d015e224865d2722015c49587e112564c34aa3956714d62a7c94893a5094e482c162887d2341015e224939121de43b42e683d32596086402b89090a12163424b87c917a1015e4e988df261a0a3c8d085cd0a7643bc87685a7092e16342a68549274a4a4418982c510ce21a441d881900b2015c91e920b00a21584181448591a610ac2f684d488fb197442344458c8e19f421683050d81080e101919886a30d4499a44439c5239543ea8e56887b12ec23c86c0886f56442f144218f36163220fc437083e108221bc41f26911086368934c883f1b3436b934a881b38ac3ef8e5c87ef034433b4389903e252a1a7c79b09521eba1a1c68f1ec904ae9c4812b26e90c164a583e928ed0c062d4942085fb1fac3ef8fe885c33dc43eb8f6c849b1aac353824d0c050b7e99f913b08824cb2166c2ad0ff5017e02f935684eb183c99f4231a32a110c8cf4203a32e10f48cf41f783ea1bec53541f58642102c4d9840d0bda41f40e341e5924606cc9df41e380ca05c438a81e30c9252fa0f1c8330b4e178c2e6816f8eea03c20a9c1252289019647e8065228e10dc8a5412b8876455a072d36b246e14649c540c189ba13cc5c0409ba5720ac2035c06d11360262034c3591c3900ee324803b22b6191c9c6809b08764de427e93a9094a030201dc649007605c42ac80f0807705c4324938d04f205e49b4809b0c9a4c4c03481bb0c8e4ea43198333252e01ac07293791b6e08249688b05039a48448d28275007602740fb886502ea1fe4084924281cb192404d86472752583c060c6cd2749026e326864901361374989938d087e10dc8ad937907c219dca708179000603c403682b1066601ac5028b890fd63cd204dc649272d019647e843f088a4daa030c3e50ced017e9b0843926a9013e2e680c10a960b7a01ed30b273609d4904400f80c25202001c17502e2000c06c89710ab225a40f185850b0e143c02f804f001e019422e83f5019a019c96092fb10f248dc68994d5065200f41828f8504620d3ca62938a80cf54aca8d80bf125d0196007805f000605c406c80271a264bea007c04f00be000c0b880d912e20f84023817902ea06cc007922900ca5ceca8a93c905fe497498591dd254604240dc803d059646d410b885f16f2200c672400f809e05c400180d912d2143c2c385850ab225c41f081e3008e05e40ba853b141601bc68994d50652026401683051f0a08c404d94c505fe0394947923b2592019c08481b9007a003a072c0e52446490410b82cd0aed039631b80e5249e4a5401e834e81cb019c2f3404f82e2000c06c804e80cb05c400180d908ba150202fc00301b205c40bc817500be01949ab40d9808e01c4229809880cb011c2e6853b00ca0264560807107c24f2493f9237270a50549c5406588a621e493f89a9246d017e001804702e205e40ba841512e20f8402f9275251e0844032845d019a4a2436c929080cb49d420a8971004e54549e489d105fe1e4c1a1405f800605c420a897107c2190c03481e5008e05d40d9853b00be0c2c032841f0842009cb9d951501b235ac4cc82092591036612491b716f6037c67340658616079445d88bf107621ac0a981f50212092202fc00302e21054027c97107c205e49b0804f08ba03349ac86d926c5013e1f09361008e563c36b9362800705c40bc820300be036407280030872013c18582e126c1013e170928e800703940bc81710006017c06c806b009e04ac185907120de019493f412b81ca05e40b8800300be0364035804f217e42f4032935681cb036402f804f040605c40bc81750a76115c23081e307ea026c072927f06164d5a072c1bb00d2190c20f88b9117a241c072830b251e084448540e5a46649d401f81090ff103660278003040605c40bc81750a7648a492e92e901b2025c22b846125f64c2c31b80670c221dfc20f88b9117a216448391b52e0e4a8c36b8ab32b7a4c3206cc00300be05e4974817124ba0c3c98990952126013c101806525f610e4170930a81af122c01040658bc2019202fc04f0bc2000c101817102f205d429d805f212648a492e92e9212a042406b802705c24c2c21c877f25f624b442092a30a9a085c44840d788ae118497d930b0c6e019c28f405f809e05c40bc853b00be49d406b845708c249fc94780690c86107c108953281af013c0b8805f20de05e493a90710bc2080c01382e1251e084421c877f1b7649fc3c880659082153202fc1bb0006080c0ba817102f206cc29d80650256) (ReplayFast.packedGroup 6 0xca470e84f7024a0ffc4a785a700ba19741ab891d113e18cc3288601154e10f222cc5f906c1115e27b812520f6169c3c8889f086629bc241405b8c72016c3f4970686531974307832589ee06fa02ec3110cba0b7c0e384f7031601740298e1d064a0d64a668792864b0c94188865d0316071c02e86ff1c3a23241544325862219740c581c700ba1bfc70e88c90bbe54ac85683a9038a084c76992dd06b20d4c16d82430bd2289a0e2c3112275017609292ad0622197416f81c709ee44ec9968219006a0174047881710b2020c11c80cf038a460a188c0a508b21b7499f4151814a134c22c83110c7a0542188c459013201c43fd42518c4a0b5a0a8c459014a134c231800302e205e44db87f50bce154a052c179263205c40ba846102f21164321933508ae000c078922d0eea025c3a5933f265a4c9c93686110c6e1dfc05283110cae0c941948151120a5c1c36b8217268209449564151a83e21640a891b5268a1a449564311a67e18dc55992dd2e0e240c47540a582f2116499a846102e2000c078933f0366049427b863b014a0c4436b8ab31b6e2dec622866d19cd190e230845d2669118622c9335267e116400194850ff6583c36b934088b319ec22c84610cf2194a230c53b280605c43ba87ad26691166230933508b2190a33cc4d30127117c049867688b3134c22c845f07c2188486380930df619e407881710ee9116622c867b800603c222cc1310ca611649938179263212040b8926d0eea0424a6388ff2689194e269842f12e9190e0ba922c8c7b06fc231800302f21fd4559463bae46247432b8774870706fc0e3891d0e5227bc1c195152a36387416492b906b2173c12146338c661b5436e934a8c674cdc368933a8c2b33946738c2d046e228c416975b122633b41fe813e8c030e5432892510d8e1b0479f87f315a50dd603d81b302d505664588973102904ee1ba837d0c01013e0ac813b0b9a013a302cbc7029e2d82301c12508d21f7c53d8c531bc233ec5278de88bff1394af545e782f20cca2edc7d10fbe3dba1fbc64907ee19ca2c8ce6b0162337a2bbc2c716b62dec5c38b790bb618122bac5ff280d10162f8893082b317342028409009f013c0ac456186b219da29ec3bd1a3d07de0df81f7038d02f62d386b30e62252c3dd81b30da21b5405e8b870e861cf426892b9194a2f1415889ff173902f62ab8d511ee2037c9e185c905c620944148f1727762304013819f01e214f405e45578fe21fac2a086890a8f169c7f48de91fce134495c8ca51dee0ac44ff8e568a83169c6c68cfb1b1e134495c8ca51a5a0ac44ff8d0c8a3f3fcc3f58f788a2317e452486b68a1709d4b2887fe860703b42e685a714460ac40bc92b90e8602240b986b70a161e240c582c50e9e484c2a3830313fa14444f5858d0d82126c18f450b9476248451182b101da4ae40bc85592ca2003c56a86cd0e8602248ab44df9ee238d46558be31ec9054e2d481532841127624e841289af325470f80b117a91356b6b8a592d5513168d28ee1232d121e31586c329fe420ca7384bb29990cae195817a88fb1a2c336447782e222ca223d57924210d260d98348887f06cc5b04429874200842ab8b8e881f46648cb843f222108c611891988403173410043499b1633747f28fcb0ab6309a19ec96b178e2df419e8bb2852f377c6288de719f224346d841c588ee58a20b3cdcd19ee37946278ddd17060e642cd415386e6201a098c13109ae059a098c4d3021a262c39387df181e13bc7db410d8262262c01084e5021904c626b898b09de042e3f58c0c8127024c038800311a5024e049810b0b4e24fc27984dd025307143ef8bde821705c42a080f10fb6042c324938f0c9e1b444bd410b812603c43ed85a7127e05d4094810b069204c2085c04707c2042c20841318126169c49f80f10fb61db40ba8179025206cc0238407001209dc098842d2dc6054c4dd89e30d8e01bc0fc955529ce2ab456a41298126169c0d980f10fb624fc023958f0966189c094829706921db421681e502621a0490194cb005a01bc666867305622b5c4bd829f0d290d2628586e712c10a5e2d389bb13fa0a5c9904093808e26cc049840f0e2e0d22085d3f7021625ea205cf710fa23dba1f6c3ed0dae4a32190c2ad04e90b1680990e9088e433a160c47908f610b4214802c854b173446d424593fa1c520e8c2b1054a0aba075c5a9142100de0928b4e801f003c0758037087e4e4201bc037001e224c9c040eb801e00dc4499150801f00dc43b8037106a19dc1ee800e80af01cc3d0400fa2aa00dc2ef938700ae48f49d2876f0c42003c430832125961d7c078853d252205cc9b182cb11e20912007c5e121de4e1c9d290ed092e1634007875f095203c43c6853d02e64a42007c057247a544c8d093a50ede1884a8a8d972596004c07580f101da1564a2e920b01f207449b182150596003c122ce37261907463c388b10e8503ae6cb80150c4214ec54e851280af43bc876805680b332243ef8c7c80af177c49c82c0806f015c1f8885d2242173432583032a1618d402b83f1081611f42f080370cee13f407584bc806f015c205864b060643bc31a91210b9a11f42f091552242173429d950b0c6a237c32590ed006e02249869291048a4b2c33b84fd0c361dbc07580590b3e15349d282c509be219437088592746)) (q (ReplayFast.packedGroup 6 0x1d0a004c0c5016e196404380d90012015403e878a818b002404383ff01b2015403e80b709ee169c21681d708f2047c25d80cd0fe9021e004805501fe0c2203ec64b08a20c24343847913ea513a02ac00909ee031c05b80c5019206fc259849f07fe1df415880870b4e047c0e087f500fa196448e87cd13820154529842d1f9206b492f81770b62081456e894513fe2f143ef8bb2823f0ac40af40c9856205e400187f51269031e00484510c96031405b84f70b4e031c21693af0d3219f415880c903820b22064c94f0c9610bc27b85a70592227c2e88e030ba6032484b40c788a213dc30e8714818b002427b80c7018a192c12240fd855e0f540e840c5818e02fc06280b7001213dc07e8071005a05e40ba800303661fd42568467126a074412f837d151e107207ec0c7064a0022063c0d9016e12cc00484510b4e13dc06280bf07fe127c06387f503561b6c32240c78b9a21b421280e1163d02de00485a70066050c200952b038a127c05f80b70b9a109458f40b7828654ac0e283f30966002408f80b7037a4fa470e83fd01b20bac01980c706c2007428983590486173c07e84b0818f13dc32880c6838b050ca95800907fe13dc0eb8423084e07120ebc5a7085a27f430c41c5828654ac004811f016e06f49f485891c3a100427b836128b60d640b981c505e6075c11681a90485075e01684ff0e0507162d38cf5294e11340164143801213dc08f87ef016d03de2d380f6823f13dc2d3864b08a2188c21680f788f24ebc07b896281ff15f416440b7801213dc05b807108a6011400183610bda077c071863c816f02dc00440e384b2095c34340b789ee06fc17583ff08021ca4047d4e72b7a5644164400d885a26ec0ef40098012003405b80ff011e047c46f892d0e52402407182b12572090c29f848f11c60f5484781d7003a52b2047c11f11be24b439488d32ace530c21580110bda038cade81e12246023a08fc8df125a1ca42d382b104b2095c25e8479146e559c3c840ff816e24b400680090b4e03fc11d811f06b2050c95c827504b2095c25e874308f205cc8428247146a0c7a0a1c1dd1392076a08fc8d3085600442f6835903c103fe05b892d001a002407f88d32ace530c21580110bda038c0f081df1762448c12c8257082e090a07fc0b7125a00cc0068009004e0b14071835b05b605cc07f86550eca0f54a54827481ff1734a1a85a707d2090c95c822900520ac428540e3855e09d205bc00d11be02dca42878a816f003446f80030f15003600488df224210bc32586730c46003433b8d270c3e0c0a006c0092ca21c52004c91f01b2237c07f811f0ca2530ca5680b70022038c0a19079001210440e285a709760034a6141c581b20864a5181c484331e749fb41c591be41e4a6185cd0b4e13fc2c640098b9a101c004850901c212c20a1c62f2a2a539c00440e3a95a0044a6185cd01b2237c07186ff07a64024a8b85890e45038e2538edf092e52b403d80112986036446f90790f7e0c4c2cf82b1082259a49fb83a901c6206a08fc0d911be1e2c08f849701fe00cc37f862f00a638740ef89bb085a19540a185cd0b3e29f4a2d4143855e448c39086610485047e07f85a7023e050c31794e7086d050e06c88df0f15047e06c88df21061e2a07fc0d901fe129405740ff883e237c06c80ff0c5e057a07fd4ad00220074a6185cd11be036427d8411058233cc07ed0b1201902de31389ce815f112499f408f92e6090a043c087255a085410b913c810f4ab429b913680cb11940324005800a021c05b80210b9e1d84076895501e2023c27981f504764dfc0a4806504f205e40b889a314263c92056c3950ad1023e37180ed01e2173c4aa8761127e023c40282af0c65023e0478179095a2aba047c131036611b4235951b0ca21fd40db84d50c8a35b41f64005824a02dc04380050fd6023c0d98d42811f049405b8087000a1fac64e87611e1603b40788021033617140a783c32272046c27e86e31eb2023c2ff8081015a3b2c1ac817b0f261e4444d8433299a062a056c7611e161c14244873107d23a2a047c7eb1b85001607680f10ec23d8c6618f2d07320ee40d98d65004a12ac775884d277620b4450837f09fa0d643b08f2d15e6008437184b51f6a3eecb7c85ff0b3a02bc0568005031a023c08f87f6816f1aa42da408382ea050c0c580131892153202dc8b112a21aaa000c76f0cba0c4402e82690586071418e8125037e03fc05b92ad02be184c01a800100b603f2000c02100022d0c40b881910b2241c04140b79c3a014ca95862f2a360d64a6683a90d8604f43e095850a1a56541ba817a8107184c01a9707010618e411c80b7019e45e207fc3110cba0c740df81c500ba24740e082eb0ec22564956821915a903f696d80fd01fe47545219178863b197402e831d038a1dbc194866925b90ca6161805d089e4c9a18ec91d11c21fd2161c269062213f42244269a15a0c4421e832908921294007805d0476237c253865d0586403c886831304d238744fd896484d30c44956826902be08f422b42c3862210f41948449094a003c02e823b11be129c85792dd0626084c9a382c31c3a09a418e84579b261f7c6cc42c38ede0b0c1ac88f12631112689d8449266910f62d384f7113e1974188805d087a13441ac894f0fea1ca456a443d8622197402e84570622) (q (ReplayFast.packedGroup 6 0x18e017862f29ce00ec27b800900ae0c440e3405787aa0e0401780331c3a54ac0f6804d00a6169c01d84f70012117c02888b7053e2b241ac8ab880a3227c0788ca30ee9013601d83fd005e54ac70e80530c5e13dc0d9803300120c6c079812f045601340e3807500a2019c07793e500ae07340318299001a2a0c565816e80c7049414e8ac906b205ec3a882ab2019015e11585a70976199c2c5828b05e20b9c0394051807613dc0d980f3005e54ac0268009038e27f435286470cd6123a026c5a7007613dc0d9802f012a5b8c3fe84bb21060c4201dc02f006600240288889007618bc70e95152a5604941d481b3063603cc0978057038e01ac02684a500fd015ea8a8e1d036604f444486770ac227ec02b817a8077018c0c586230ce601843ff818b124200ec0954051805e0024028809300ca05240318b35124219dcaa189bf053e0c9c4b7409380a200bca8a8e1d2a56169c2f185cf00d5014601780510c5e3874a8a952b094e12941d4806b00ff04b413582af01d22012035c7210486265c3304051805e0024031805100fe01ac0c583dd0256188ca6091230ce60a7c01dc03b01361d0c04480bc80d706cc0408003166a01ac078829f01fa0ac495c809303fe00ec05e8a0e812706cc26987b30e8604cc06f85db0aae3dc203fc00900c601440178921031601140018179013200742ef807f0f261e4431680e91bb501fe001802f0066169c188965305620a0c146825704aa4ae425e82430b1603a43a2873480a30024031802f00a224840c5804502f22cd404c81f900da372c15894ff25721e4c0c5817900be05d41248323059e1dec1334063855e0c443ff4051879a01440c58b3503a20a7a028c62329820744675402f805e01440bc80630c9a01fc33b89790ce501fe028802f00c6268c0d9806f29c219340ba84f7012e01f403f82b113fa278c54784f080ff0c44028406380a2018c188407d813e4efa031c051005e002403184f703ca13dc49087ad055e000c0788179036607441e6806b10ea22cc10485be80c701f40318649012606cc15882af000603c40ba817900fe097c12e896308f64efc0b889df0fa6179c3ed88b3098a0be407d833c80ff06cc15882af02ea2a3c25c96e3017e078c0b889df02320fd2031c2b100c610b44fe86210e2901f614883370e29018e2f785f708f226ec34e94eb066e1762028c02f0012169c03181b300ca188402884010592227c2bf85810b9e031433589f500fe1e143b6807d08960abc15883cd0c0e26ec0eb812f0496590c082861680fb1e1403e8de280ff00bc028800900c603144fa85a7113e03c403f807d0eea05cc6f1407f8012018c2d3889f01e201fc05b844a80ff002403185a700a2227c078802f018a27d433582c90b9e16042bf80650802140431081b3055e0ac440589bb2572075c4fe828d2c86096c05f813300fe05cc473407f8e861f4c03f80df09d21cb41a085db0579031616485cf018a1a1415840c580ca1884338864900ca1884a17867108962b8407880b782e61dd203ec2af05620a244dd4051805e0024031805100ca1884339864d0cee279c3c388a480a30024017806300fa03c403285a7127e0f740d98d971be63e0c207805102e61f6c3e984dd01f604a2028c02f0012018c032867700fa1884339864d1b2e01442fb81b302f6112c2de889b01360abc1aa872c80fb0f7403285a7019a0a94a368df30975018e017800909ee01f403180f1004e058c29c817313cd018e004802f00fa018c27b83dd016e456c01784f70012018c03e80b7124202f409540b792420f744a58089016e09e45ef80b98fbe303a05bc0b725760854105935128824bba05bd2c1042a082c3f39441122d01f627b892100c604ac33b83dd129615640788875086a01f43c381770a6a02dc3dd80bd011210ec0728c16816f456c21d938c80fb156407884f71166085405e915a80c713dc31086730c9a279c27b83dd00c6156407886210ce61934252800f094e248433b894b09a60d5c3c381b311620d0403e82b107c6074406a874302661e9404485c50a2e59641de8f1480fb15640b7406382e613dc31086730c9a129424b84a70cee169c802844b01360ac42ef816d2cd216f4576837b011500be004802f00c6071c253818a80c705c400180f102f200bc021800903665b8c023806f013213dc231806307fe12cc03e88b30cae5354405842d2a064edc188407d80de000c0788009042e0c4427582b1276e195c346404787be011c05b402f801201540bc802f018a0f7c023c21729ad00be0048055062200bc00484f708c60ffc02a800301e205e415782b1050e075c0318657008e085c23b4047800603c40b884ea805f002402a817502f2000c240807d0cc6031c0378099002a00bc02387b100be052491d92c909a60b2c0dc80a5055e0ac40d993b7050e08e44dd87b3013a02e440e88230186217c0e989cd0c1a49ec21681fb147d031e33180c6810f017c05b821704224a8421c929e80fb002402a8923000603c40b881b3277e01f4269866309d6029404380c78012031602a817907be02de96482092615021e158806f066a195ca7489fd12361b349cd407d82f2052410187b500c6011c07d87c3155501560e384f70316129416f82b12cd20ec43c582af0512003c331805501121b348af4055855e0a240e385df2ba2) (ReplayFast.packedGroup 6 0x142448485cd0a5a153c315817b2bfe005c103803c80f3064c37d867508b619da014c099008a1dec3bb877f0ede0ce404d8029002e01e40428ae70c46021c0d792cf05fe08540ba9158810b0ce43b7877f0ef6011404c877701361d540148079001206cc2e695d10d7a1e749ce877900fe169c09885e1271d01fe87485cd0bc6000c8a9818b0a9a0bd438f8a9301f21afa03cc3d5002e16a4508895100fd00a602280990ede1dfc3bb877b01361d5403c81b30b521dbc07980852412284404980290d3604d2042c7f114e60a545f04079808a1dbc19c800900f200340d98677010901e63bf877b0ede1ddc022809901360ce4004876f00f22b9ca1485ef2d4a02160798085152501e69ce808f01a601e2004c76f0011023e0d381b3011d026e2e687c5273e4eac30f809b060a1c9204dc44502a5026604c87f10fae3c5c1a28dd081331f5c3f880450b9a1dbc0f785a90bc6049401381b309ee1cdc65584af07de0b8426f866d0d16251a03ec2ad0621011602281ef0ede1f5c3f8812503661cdc65584af00fa0d2c76c85ad12e61c3c345800707de19b4170407d808a1fc43eb8dd0808b01142e7879d0ef61ddc3bf876f0672049403e83e92ba20f5435e879f1d52193c9ce90f5038619dc164813100b62c9ca558005280a4e8c9bb848b2346033c125934480fb173c03e80990f8a054c9cf861d088902660d9876f03e23aa4049939d0dce0b5c3b48657007b03cc549803d0fe2140a049c5a90c92131c362866e80fb024c0d9807c8127173c3ce876f273e43a49ce81f11d52212c37382d712121da49cd85e30caa024c27b85730071024e35386cd273101f62e7876f0cee0b2403e87c5034e4e9447b80f3010a111a03ec2c90ede07c47548649085a1a9c373808e80f303cc042920e808b173c3bd877f0ede1bcc3ae8993036601f403c80450126511c9ce40938cee2214164944d011f03cc9d1920f010a23da022c1250b9e264c379875d0bea1c9c156933f06224d1433b9405008a0b24993934101e6033c8c1971701ad01e62e789930de61d5c074807d07a21dec3bf807912a2021e3b781af06961f8c48c407980f201fe158933e80fb173c4c986f30eae0f443ce877b0efe1dbc19c8567056e01f403f80e903da1ea42418079273a1de40c58039012e0ac40a840798c3e01e203fc2af268a531c99f407d87a2159c2e789930de61dec09e807d067206bc157805706562ae203ec79d0d7a07b417b807985624d1203ac49700cd01ce0e385e103161d7c2d28a1b0a1e01b43c88073116218ac014407380da1e440c581c70ebe286c14780530bbe0f4c121880707d20f8c15682de80db05cc2ac4067a37218ac2c684a912ed018e9cd96432411017e01c81c7092e169c029805f0b1a129400780f10dda001c031938504f201b403387930c56148c4bb406d8b1a1bb4036834f02b101b63f2890f273901ae3f88f6e80cf1e0c458939d0f4a379a031c1c70072129436b800e80bf43ac80a844121b9014e87490db0882404a022c67d04a100fe5a58123176500e60c5817900be05d407887fb067200e491d938526e2106c20c80452592014c42b93c5259206e49b8803f03161fec157827100c651fc14387b10f6602740618171251d018e9c2808703e64c2a022d371007e062c59a804526160abc1588889013206ec13882570f6601b43d8809d251e0424185830c80a70b2c71e89cc8073062c3fd80530072018c96081b9236a215c033817124fd019e9e2936b007e062c92592fb28fe1ec415782870f660274061406383161fecb2986d7123500e6029818b0ff610e431b82af056209c40b892790212018c95e8257166a22243d892f10f6600e4108809d071d018e3bf82cb042e223c97883351779014e91a8439246d014639984da809b0e843f884a28077001c2f88405038e1304200804d0076057c2d381c10fea2474b23816880770ac495c803a809b001c2f884c10802023c00385f1098254ac20281c705d61004394951727d200ee4a78242805f0ac43ba400d89ee2612004c7e311c9001e004802f007613dc0d9800708c6019407b86232a8627d43a5807d138e015c07191c9053d001e01d84f7005e00cc004862f00a63874a9583a9009a08b402881d7001a071c001817902ea02543a58a691926015c2f4800703da282c3278767053e03fc2434007aa5638741d4805700664f4c188828d000e196a02bc2af0621003601d84f7005e18bca95805103ae013470e80530066117c324864d00ae07b415b8353065e52f41c0800c80af002401780330c5e014ca95803b07fa013402884f703ae3874335830700c61934324864708be015c0e88ceb2d2208d407a934e80af002401d84f70b4e06cc017862f0066014ca9583fd009a01440eb8e1d0cd60c1c03183d900ae420c21b406381e2193432486470b9e415407e8381076a1dd450b849c80a3013401d802f2a563874029862f0b4e13dc0d9800929ce093c0318311038e01441c0800d127e0f62006c4f710f60d4c363800d15061934199815702c2278a028c03b09ee0024017862f29ce018c18881c71c3a014c4a786c700a2003415b8353150612fa028c063007613dc18c8009005e18bca7383110b4e01440b98ab880c700bca95824f0c5e539c0268e1d0b4e00ec27b8033001207b403195f904c601e415080e900a1)))) (q (q (ReplayFast.packedGroup 6 0x68c426882d01aa4ae4bad80ee818f17442e780c511521b1c07982ad23e6177c36a91ea818b173409280f10b9e15ec04280c5067e303c5ac873d0e8613445e280e5173a2f8c0128021018e0afc0038b8681cb173c06280850e861cf42688bc50b9a04945ac80f1140a1bbc06c8c16818b04942e78085018a3dc40228ccb077a1fac7f38fe909a23bdc0728a051fae06946f440e5810a173c0628f710fd63fa40228fe709a23bdc1de81251996395c05880e501cf17ec6f440e58b9e395c7b887eb008a1a4c2a38fb6818b04942e780850b72037c27280e51956031471a80b107463bfa062c1250b9e02140728cab0ae203147b2866d0d161a3c4a38f8c818b039406f85cd0b9e021407885b92572090c7c680f5018a5a240cf827d076e05141ab833101cd03162e681250b9e32ac2d183a701e215ec4268851105a24a4a07952314e2046c06289610b2e1bd4bb740f581ca173c04292b91f1a090c2e68125195603c42dc857f03da0ea478b814f078644e408d82bb01cf001c6e840e581be173c042857f077a5d443f587f1109a4eec41688a101ce03941cc89f701de4ae407a81ed1e8e0dfc56a40f58b9e1fc407289f701de4ae43f584f91c1e2b52077cfcd000a13445028b211dd9039609285cf0126039422a40e7877a04942e780852ea24eec4508fed0fe21fac14d859101c6024c072c4d100b2383c62940e3aea24eec450884d105a0ef44538e6d09a2384c11b89131c46072c72e40d5824a173c6558f71067e15c495c894708fa3d92042c0850fbe0cfa062c4f7143d021606280d50b9a049407887df0bb6327c2688ecd010a22c413b86f505f63d9a042c125018a1f7c64f80d50bb6038c71480b10ae215ec34580e51ece1c4c299852f02ea039c1b8808f094a0214174840e81cf1c4c2688ecd024a327c2bd970b010637546e240e5824a03143ef8c9f01aa176c0718e2901621344766859d031e3712071c4d11d9a17340928c9f01e2281437781b101b31bd417d40d78cd6028a06ac5cf008a1f7c7b640c581aa0f2cb538853127a2144a0780df0b721ad43de8171018903561e596a710a624f4428940f01be173407885b90d6a13943de82ef0bbe1cc420a87da81930ac4017831107ba0b7a062c7310b72427c2ef85cd01e217442e784e50fbe0bbc04184152406071c3ed939327ca53cca39892e81873a647b8809f8bbe4a1a048c01106dd01e603c818a810700840928005193a06cc6a180831eca0f2c7ac8c4d0fae3fb44268f61074220b42688a0503023b2a041c083000a00846e185a9024a25442b38e27019e0e841588ca512fa3b2a041cf590b9e370c01083d107aa06a47858e8b055e289c53a405b8956053c428884f24ae503c47d856b05de1514359873112950146092805b0e4e01447868da91915016e092868b163606cc4b98693171a38540898e0519fa38641de890c80a306cc0928051090202b402d87f1013d016e2d4848107d20f5440286bd0106284416b805a81071234240812500a2033c04187ab2341020e40286bd091a0eb41ea83e90902049402880ad09fa07ac2e785a90f3622c402d80911d52025c0c5831513ba10cc041817b06721fc464a83631c3d02b627e86e301da02b424683d516260f941bb87110f2601540bc80bf856202ec0c540ad824a033c1569187230a1abc368944d2311027e2698c951d0a34ec4f08bd4812f025c55f8150811f00443c940878b52329203bc0e70a05017e292841280ab16a44c688b112be0244337404b809605e402a81c7037e00441ab83591c3a247402f808f013e1d0c56a838300ee13bc0024077823e1d0c0e38087000e01dc9fc820d04be0e5a04fc1c7123a06fc70e81312572047c15880bf0c6609a4056405f838e0d5c48e8359037e387402a81b30672191456a857700be0ac495c860280ab071c0df801112ba1094436800d0df60434102951b0189012e0bc81c701da057400885cf12aa06fc4a7951b0e4e1d840e38359123a0154322804b127e16ac3b08727129e0a4c30a83bd0fd60a5a02fc001266d0156008894f0219004604f801100aa05e40e340558022027c061817903160d6470e85df09fa062c25382df00aa0ac495c8ad501da017c1f44093812628aa061c1790022027c15782de81831cb428984208023030c060809f02f208ec21584fd11a617e42f68011000e032425280d50821032656a92b9056209d2060c0c3013e0ce4064835706b206fc11d842b017a234c54f85f90bda00440038411036603042bb973705d2035613b8ad48193030ca4240c7978e1f7c5ec409d8a3e1f7c04e40c58c8a2b52061c09f000603b42e68511017a169c00381b30bc605cc0bb87cb15aa4ae463a82b1017e09d416188ef08223e0c56840bf8e1a2df205ec4fd03ed027e3c28787017a4484325809f297e13f4458809a817b1e14490894b15421e1c03680f102e602f4003843109fa1f6a05ec0f115aa1bbc017409f89fe173455484ec813b1f447bb409b8136173c55080988137248455087c50133001c56a403b89ee00ea049c7eb0ba9023e1fe8130810f116400340858df2448203fc5cf132501e62a68482808b1dbc3f882e0807b094c6534029813201143bd87770efe0ce4014850912121e743b781b30326002403c939d273e00f4298813d0aea01fa01ec75b0ede01e487480030366) (q (ReplayFast.packedGroup 6 0xfc076823b002201dc01c811512f20f9201fc03f0292055c030406780ee19dc039402d8b4e0524016893e80c3019c03d87dc805b019c2038409007e05240ab807b00c2060c0c3838707020de40c2802d015e0b1c03e817102f201bc19681d502b902be0ab814901da005c0a1813c80fb02140a48381007e161c0ab806700f60b1c44180530cee1d84084815c80c302142d3849700ce101c0a4815700f61e7440884a90b1a04a428282c700fa054401f81570292019c03d867700c21d84008878d15161cc40d9817b01aa05142e29679109e23ec2a28279021501f604284970292019c09482c70f3a12a425384a5080e00fc0ab807b290a05443f5954300c230345cd82ad0e7d01ee04285a703d61c9c03d84a5092e0d3a03dc5a700f6064c03b407b823e064c039912100c20452039c08503160c841ea888280cf055c0a4803f00e6019c076867702ca01ec092802700fa1c9c3b583210fe2079c476801918262d545ea872f023218c41e48bc080fb052403380ed028d01ee001806782ae052401f85a700ce01dc1f085c30d2e22c40a74077810a521401c817900ee19dc82a893f12f253aa03bc3d500f9019e0428157029201dc033888307aa12141904067810a05240ab80770f3a169c0e380530316129424b80671162054203bd12107ba02ba039c157029201ccaa3817100ee01ec057c305015e0fa408ac2ad0ffd02be042879d0b4e18840308977055a42b49ed835080f702140a480732a8e05c403b879d0b4e071c029818b092e163408a83050a2501de042879d0b4e16bc1ee807680e7000c042814902ae03b403d879d0b4e01cc33b854b00ef01dc0e34073829203b433b807280f702143ce85a7086601eca858549115e52b40f382d9055a0e0400180af0b1a125c13a415782ae052c0a492b9007e05843b080ed058e1fac6068c1517ae09e43cc81b301a901d604285a70072023c029807482af055c0b4814b0ced055e04281690296055c17682c702924ae401f8761002254f43c680d50e361fac151802517ad05a60ab814b02c200443c84161807e4ae43ee4157a57200fc3ee815702924ae401f876101da1c6c0ae82c682bf1e0433b415782960fdc0ab415d8fd60a8c5eb802503662dc20abc14b2572054601f814f811e1f720a4c1490e7a1d0c0a6c0850b4e45ec13b871309c631d44ac83790d32023c00884991d7a19242664149824a00fc0d98149182e2dcc5ac873d0e8613445e28915170d05263ef803e828f1f7401f40d58fd62dc201fc1470e7a02140a482c7007e051c5f585a70592178c0088bdf09a61ad413c81b3024a03545a58743039613445f08bb305f6083c37a976c82930034013803e828f00fc8478085058e00fc3b083d117ce2f7c164810f810a175c33b88830a4d01de0c5805327b500fe21f8bc7007e2fac08784d309ee01dc0768be702862f8414a80088287064c004407797be17241e182c7029e59e413c8851109e503c47d805b00ee20141f486b30e62050a087c085033100fe0a48bdf0d6a2f1c3dc803f17c206cc5b08b6b01e208bc3a1403f97be1ad40d98b6102fe171c1e287b90f2e04945a5859d0e86134495c8bb3007e2e3c15a8913073e20fc9dd8933112a58fc3de8225044605340a38739061e1cec08782d28297021416441498f721cf20a1c4dd04f235d42a2413d928a2dbc57f8baa815305f4054409b87ba026a09ac3bb0765043608689c280ef066c03b412f8b520eba095d539128504a648485ea8243186c1fd411f92121c7208cc5a90ee5044609d85b6821b16a44d2410992125612082c5a91fc103fe2d481fc81fb253440240fb9212580207cc5a9128d03de374811081eb189412640e58b4e12f2054c121015103861dc814a81ab03541e583bd17d503565b083bf16e5031e46a882f193e329c3f187d7195232ac06380d518da12341d8952f0225035646a888110aa233c43880d502261ccc3498a4b06ba569a06ac5a90bea07f464597031861031e64f80df036630c2053c0852a4a144c05340c5810a161410d80e0813f1d3c32a8038810b17442e78085013e12ba061ca05027d027e2e880850b9e04cc0928571013e030c3ef8d73187e03146b3975b17c6211468688c70f9e251a062c5d1010a173c06187df02661e8c3b78540805705f4283802b1085030e04285cd024a174461885cf02661344690839f02fa35443cb8d45013e03c40618d430b4211c45f1953519fe20fc5028c39027d030e2e880850b9e35446a286b50b9a0494618809f0e8e04cc07880c50b3a030c09f940f039624ec4da8d2e818b027c04285cd024a174461885cf02664ae467f80b11a8a354435a80f10af63e1c41f8933136a34bc15f800719d1030e04285cd01e217442dc857b0ac61674264813f04f21c4cb85409f810a17442e7833f0fbe2dca042c085018a173c04f835f018613d406285d10b9e027c1af80c30d8e03cc2e785df0fe24a1c7f3409f818e17442e780c512fe16e445481a310a2503c04f8c0f046a39fc3a192b90041027e2e785d1018a049436380f301aa332c04f8c7a81ab031406a80c38b9e174436380f30185035606a876f018e17442e780c512fe16e445481a310a2503c426882d2eb603bc2e785d111521b1c07985cd01e21fac7f485fd1d82165c27b928681ab1dbc06385d10b9e03144bf85b91152) (ReplayFast.packedGroup 6 0x1f7c0568fcc82b70e8c0ad40a9815a03fc9d980a8835f06bc74c41b59c5606d47bc41b18fa23b5a0d6d5bb035906be3e88e96835b1784051409f8022027c3c841ab8fbe18fa032c0650c6a06fa05fc0bf2a9e057207bc5a5018a259c23c80a2809701dc2d3815100961cac7bd8792818f006c3c9817b01ee031c6248edf0145031e40289df0f5209ba004c0c70011038e0718008834f229c00441a58bfe00220d1d5eb001106862c88008833f13cc004419d8c2a00220ccc603001101360268008832319b400441878e9a0022042c08512b106164f98008830315740044101820200220bfc7b7001105d6400800882df0a4c00441698bba00220b2c0850d6d0226044800882c31ccc004415d88e600220adc5950011055e042838a82a302144aa414f8b2600220a4c2330011040e0818008828f09f40044143810a14aa09eca67001104e65688008826f5d44004412d8c120022094d7370011047e32f8008823327dc00441158b360022088c3cf0011042e4ca80088213156c004408b810a022a083c085043503febad800881fb5c5c00440fb810a368a06fc6bb00110376725800881b70b8c00440d9ae06002206bcfed0011035610e800881a35a9c00440c1acba002205fd535001102ee04291e6817359cc00440b7810a40b205ac0db001102c605880088167037c00440af816a0022056c0b3001102a60838008814702142c6409791f2002203ec4e5001101de04285e28077021407680f12572256401d84fc80e70d0c7c6405f80123a5402f80dd078e157a02fc009134e3a5202accd7001100ee1d88076806f0c4416f402d810a017a010c009016216443ef8e3080170024040803b01110026005843f024a002c00487b90e7a1d0c2688bb3005a00845a58037058e01545c78dd516f9015600580090f721cf43a184d11766281437780d917c1014623a8cdb01f21a6c06b4037810a00b4010800b1696168400485cb07961ee439e874309a22ecc4ac84d3045e2f84489883f12662f7c35a974103410026028800b17d62f9c004800b052a2f8401b819301e100de02a800b17be2d2c03980ff006e2e3a039c00b16962d84005829517c223245d9802d00422f8c2618b8f0bea2f1a02ac00b052a2f844648bb303b2256c5b083d109862f1a028c00b17d60144092805480a30214028800b005a00844ac86f708ea03fc2698bdf17421d2424a8b6080ab002c5a5802d00422fa4347807317c201543b88bb280ab002c02a8ba101da0b1c3b0802d004201f45b08605027101f6039800b0ec22f1c02a8ba107822d2c5f483a7005a0084347879500a203b40698809010a54f432786b307ae060c163800b17c2141c5d0802d004216840be879d13162f7cb52944d0e0211c42e09657033a1a0c159889d04e60ae42f0930680e70214005805517422fa45a5805101da0b1c3b0802d12aa01cc5d9807d03060f5c069953d0c9e04b427e944d0dc612d4157880e80fb002c0168021096e2d82039c00b178e0f041d38795005a00840d98b610c0a056c2e281372272213442782271252223405494a080ab0214016802100162fa43478b4b00a203b416383d5100a0fa41f2822b17be034402a80ab00e6088405d83a9176601f45f0895501fa13f42019219031501f63ca85a102fa07a41f5407387d20f94068800b17be0144115880507aa2fa41d3802d00421a3c3ca85a102fa03b416387610f3a0a245be808d00e6565c12e86290f260e4419c82b300fa2f840f483ab1186249c5d98a2929420b7428c849280fb189c07d853505ba045a039c3e907ca03440058bdf00a203b4163807317c203f4037808e80e700b4010868f0f2a16840be800b03d2230c4938a29062e0fc475d8bb280df0fa41f280d10f26100c2b2405581da0b1c0058bdf0b8200b4010847113160e9c34787950b4205f42a1950f11961414283884917c2064407e811b12c101460058b8f024a2d2c01bc00b005a00845f18bde8017015403784d1001606cc01b813f17761f7c60b876101da255c5e740378fbe0214037812500e6015411782c722f60dcc13b868b140a06cc2688959005a008401b8761100e02b4028896b0e6224041b34037806e303a039c06f00aa2814268802d00422d1c5c58be31771015639e81250fe206cc0398c0a8017002c05c812500161cf4042800b005a01bc4ac84d109fa0154180895f0c4a1bd403e84750d3619ac05187df16b2296c5e2407d8fbe00de016803700410156037802d00420ec43ef803792922d62005c1b30a2a01bc01681eb006e049439384fd00e603b4371807d06e60ddc1d8866f100e0444327800b07ca1c444588055012e02fa005c0850c9e134409885a9055a5134b87964d014a22c434195ff2762002c00e80c080fb03b4163876100de1344016872709fa0084180868b00ee01440568367004a138203bc95f0602189424686e308ea1a6c3a483890f22194415780b680e701bc3f8807300ee0ec42464077805a00845b78953175500de0d9806f0fe22d9c60584d10ec203b45dc8bcd058e0b5401b4073805a00845aa8be3128901be0d9812509b2035401680210b420e6c3f587430fba1d840768bd7058e12ac42693bb105a22840c6961f02362e6c01282a312da0f945c28c19175901869dd88a1046d00fe04283b10a1209ea016c149129e055c0a485a7005a))) (q (ReplayFast.packedGroup 6 0x1dc019840b013a09e486e90db008206cc09980490f3202cc9c492010d9a1b4435a831b270e4e149968f170932419c14583a5009b144c0514049801a00cc9fc809880831b1c0ca93888067052c01980378ec2002c29d809100220f941f4880512f2023c2f28038806706cc006802f806203cc15791ec804f052c008802712f200bc42d878c805f009c006814b005e026a018c0310fd60472017c0330e12001c013814b02be1c6c28a800b0a7602442408171137e21d421a81210c36010445a827f039e08e40174033801a009c0a58709000e00cc0af871b0b4e01dc24b808b0702201c56a4027801614ec0a58091011e00e438b871b0a46009a019c79d15a9009e2d380770296002c29d8091007223bc0a585a700ee002c29d80910072129424b808f001a02dc013808b21da1b5c8744027801a002c29d814b01221e741bd838d006643744cd90ef04da09e411e844280330bf4205400d98ea4ae43cd800b0a76052c04885a700ee0534006817100ea0ac455087ff12ee02ea006d2b9001614ec0a580910191002e0138125001600640a58011001a31d4078822f09a21e6c2d48048804f002c00c814b01e20034001822f004e04940088c7509a216a40bd8163009a18d407d800709ce00da026c14b00221e442a88053009900de00580f1001a000c00c814b002205ec0b192b9010a18d401b800f094a0ac43ff4037801603c400680030032052c008817b02c618d40a281b3257203b41178027036a049463a808509a613442d4868b060222c41c983790dea057c07b85550a0a00dc05580e507e2365c37f8f83009e01640898c31047a02cc8d640598b3a0634abb8520809f327c0588e28806f00dc0818ecd04c2327a01bcd2104c2049a013c125006e002c00c814b0022003463a92b901e208bc268879b0f4616a407681b3004e013c024c2a702da0594100858302861cac02480e50d321cbc4b38a95013d013e3ef804f00b230fc64c8061026d01660a5801101c604fc6868d3f0246038419d905e809f1f7c02c80e31a5901362a8854b01ed00de00680192572002c0a580f1045e134407687df1996395c77b8fd7018220b44518237004e3cda00cc00b001a134407880ed0032013c09280370fbe3edc6658e571dee37546f440378032013c092800b001a03c40d980ed09a200dc06787df053601340bb82b122fa0f6c1a380d711150136268804d0562000404392ad230a0b44165918b0f0e45f2026c2b122cd00de02c87df1c262f8c776401980160034078822f09a203b401b868b2b4603e421484df110e1e5c04186931c52044c20685c7003211c40be88430b3a141492440378016003404284fd01e201340d9800b006e38a47ac800d09a23b3407880ed024a327c6ea8468806f002c07880ed006e013c09284de809f002c078800d010a13f4026c0f90d3611d466d8105009900de005800d010a13f407880190a1e00dc07c869b08ea336c026c9f508461d3c0368a24806f0064282800b001a021426980f1045e13440d980830b8e1e5c08f84711a4204fc67f8599015e0e74a87836d06ca0dac2b640198016003404284fd01e2020c08f801908ea06cc67f8be3024d00662118106801b002c00685a700ee134c078814b01da06cc09980190fbe1fac1de8fe90346022456a4019801600342d3807709a603c40a5802701da06cc09980190166051c428940f006e1ad4177841501f6026201bc00b01e203b40d98133001a052c0138019028e2134494882d0022000c09280931f1a0e9c2d195230172046c71a817b006e003c3d386a30d3a1bd44b3878c806f002c078814b004e03b478b83c3028e2144a07884d11b2172405985a700ee134c00881b30d9a1e9417784cf0346105421d856b006e146c4bc8f79018a013a00cc00b01e203b4205400d801603c407681b3026604940498005001a102c0c8811f00e500363ef87eb023202cc7f4400b8032002c092803c8017006410f8243211e1904026800d0fd63f940d985bb01b6002c15440378d9a1b5c01b400d809a0034121908f019a1b3436b81b31eda19dc0cf86410b7605fc031c0d910a2503c01bc2ef082a018c01b40cd9eda090c026800d0cee169c8478003036601dc00785bb094a1bac0d3818b1c621a8c34e851c809b090c8478641000a01347c4868f074e02fc7b6404d83120e641dc87eb0691006607881b3003100fe7b68f6117c638c200cc019007e12bc0de80b30b9206ec0988125027a04b201fc0190276013407c83b10d361a8401f895f091a2a0428e944b0d8a51dcaf88003019a043405e818b0be61bfc0b982f8809b423c00c8125009a034437580d71f66394c7b68f33199209046a58eab067612341d68ef281a335bc6b18d0b17c630ea00cc00d0b524ae40d08677211e07040e180d11eda3ccc0928003032601dc6648fd30ed61994190882d0032228c11b8ef28387003433b908f257216a46a68d3b024a000c0c98077187604fc3b58665064220b400c88a3046e34a20e0d2b9034207040688d0b024a02c461d41c19ca604940588cc881a3423c375800d033e02cc0d180d101022144a0781bf8cee067c95c85a900ee01ec3b583210316201420a8740834312bc0dd81bd01ae06fc09281a0837f1f7c0928021194d06f644b82e083770ef41e58f8a83730e8c05881a7047e042a09ec13d08aa) (q (ReplayFast.packedGroup 6 0x5400085a9001614ec0088f6d037a0094799807f0bea0f4437986b31ca61d5c03b814f1d5603a4075801302960b944c1876b0071004e0088001002a3db400580251e6606f42fa8e5300263ecc5fe8de480230054009839f0002006c95c80f900221a2c09b81912776262445085f5046e3caa00dc0b30026007c00e801a803f000400585c50026049409884a3007e0ef4096401d8166004c000807d003a38c443181a7012e3a54375859d05ca3dd200ec00101660ef409b81a510a20204a07801c8027005400081250366002c6538cc91876004c1de8137016600940d280d710a23254040940f0bea128c00ec14b037d005600081250366005495c801d199230ec643801312820eb42468c76803b000400a92b9036600746b784af1a52342c03e88c9075a04fc246859d0a52025a00ec0152572000400585c5003a007c7298ef311920eb47e9848d0b3a05d4755401f803a000400a92b9024a06cc00580b300fa007c7188e110dfa0ef41d680d7091a23a426b80f3055a0d3427b91ea803f00040dc81a70d160ef44b98ed4803b005495c801b800206ec0de81250042035a00ac001036600544b9868b003606f42578013032226247b0401b92e61a2c1d68131000204940d9800b091a23a400c8fb31ec2358c6608ea31e5617041cc86b9026a059a00cc001024a00646648c3b12a631da00cc0010a520614056805f1a99005609280011a523bcc76a8c871dd202cc08c4013824a000422a8ca68023000495c80f900363d82006c6b3100900060928001001a004400a8f650032134476c801309be32ac07c839f00371a2c05f40158366004c000801909a200340418015023e348200ac7970016004c2e08001003200340928083023e30c40c38be30056030c67f4013800200642688011001a002c7ac8f711d9a06cc6a28125193e02b42d08111107e4eecb1f84ab028a3c340978e2908d21a4c0c740018366004c00080110fbe005472b8693015e00642688ef70a7a039a00ac00100221f7c00c84d11dee003400a807709fa002c0d98d73004a014479b40138002004400687df1f6d00060d9800d002200043ef8125198a359c59d8137034e2134726882d01dd000600c84d100221f7c092800104ee2814345838502c202fc0d98c3f077a035a000c1250fbe006426880110016000445886ef0d160e1405f8ccf0226141c0a481b3187d000609287df00321344008800b00020e140d98013199e30fc08985070291004e08c8be301663432000c01901f2049400082590d360ec423a87df001a005403b84fd002204c40d9805114f6004c04080a9034630fa009c68b002200540d9800d00ee13f40cc808d055e19ac00c870709a21e6c005853b0026578401180a7050a1e2a009c68b002200540d9800d0332023400c879b014600540d9800d00ee13f4335801909a200442c3811701ea0f64142878b03310006006801500ee13f400c84750cd61c1c00d8131001614ec00985130366029418d80010271004e00690ad002a00641d880f90e0e006c268879b02ae028c13295e1002653fa00dc0190f36005403b800d001614ec99580cf0a2603e483484a1215a028a00cc00d0022001400c801b024a024c07f883f277604dc437401b8022006c09280928037003400280110032006c1d3868f017d006e008800d000a00647c6811f10dd0056008800d0262002c2d485ab0af2163c4848005012602740be80ad0a0e00642e08471002a006c421801d0f2e06c444c950f126e233c34980df035e007c71986b5124a301a00fc5a901aa001200ecf8d00e61e54a87401b8b82141c41f884903d215bc3cb8f8c802b16a4008800d000a04c42d5809300320614059886e80230054008800b0a7606dc219894a80230044371801b07ca0abc000933e8037002c29d80150fea0f9c00886e30bda52441b0807100360abc99f92dd23da44ec109816880370054005853b0bda0d8403894910fea0044371800d026204946e98129089e006c87490cf202619a4849401b802a002c29d85ed29220d84038800d024a374c09881290bde0034005853b0bda0d8400d847f00e20074a4888e30fea0f9c00886e30f3a208406380a30f0601bcadd40158366007c0b8801f002a0f9400886e3031618ac0aa401f824a005440286bd16260f9400886e30ec20034098801f031602040bc80950f2623d44098711008e00140b780a90d91007e00886e30096117400f805d267d007e3b08011002a0f9431586e30f260d6400686271162100ca8d8125100a590c14480270f1605bc0ce87eb0166379a00ac125036603cc00a815100221b8c3b0879d001a002c29d805714c2062c201801f019e59246e9932b019628140b580a1006200b4013806902f5007e0d9805701e60abc07e401580221b8c3ce800d001614ec00f8057031600bc0c180d32a7a5a94b878683082600540d6402f803e0044371805703161bfc00680f3024a009c018803b055a033c07e4027a40248248e881972235007e00886e3001a2abc0bc801e8023003409884fd006e1c2a006c1b3001a052c0088037005d0046019800d0296002c17e8279001614ec0a58091001a009c04e803300224cb42d386f10f3206ac86d90dd0b8a01dc269813701662144900940f01e60c6c143828b09960e94237804c8067009c00685a7001614ec0a580910022) (ReplayFast.packedGroup 5 0x1b3000600142dd8001000600546a2800d000e002c1ea812518624ae42b3814b1a4201ec004813f211e1fb4697400d800a000c003800b07aa00540928c311a8635142d989511b05002e0028003002a002c6a18125030e343c6188d450b660374120882719fe231407c868b02b9002e002800700161c9c95c814b09a60ab433b801108c209d2003c005000d002e00280030b75001e257800380021fc40008005001601f400380b30b921f5c00680830296000c12192b91c6a02c40dc809702161b349f8400d800e002c05681910d9a04541ae80d680070014003800b0cee000c04180bd01020402001c0050002002c33b85d70166000c00481a92411000e00080050b4e01dc00586770bae1f8c03e80b30336423c001800d094a003c366801100c63c52008c0052572007a006c005001619dc059818b02564822004c0050002043c078400780021fc43eb812519560034645807f0d66002464e86f30eae001c6234009800a002c05985c9001239fa006c0050002049400885a90fae1fc4655800b016601dc06c8851281e003464e92b909ee044c2eb867710c631b440292091e724cfa006c00b016617244a98e7f001a31b2005c00b024a00043f88c9e8023000400282531465002e00081890026004401480450016052c0c08131002a020c71489bd0b42056c34982810032211404b8d17006a0eb43378873118e244405a83691d9a1acc2488dd50392050436f83f9115a3962009c0110312005c00d84fd00263cfc24d84a70002001427e85a70c160114005867700ce07ac0a9800300f1004e000801b002e00440c480130fe2013a009c001000a13f42d3801d008a004c005401f80f61daa00ec001000a000c8888045001619dc0a9807b233e05643e3401b802e00440c4801b003a12e479f89870086019200ec0cf0302001433b8230803701dc2d3890903e9005e0088001003601dc27e84a500161a6434f8045000a19dc033851d002e0b3200dc5a70b521ab200cc48d00323d62008c0010022005404180450016254407c83d50d16006602a8e8c802b1fc40004011a572002e00087e300d500163b78001824a00040088243007a00540d985bb0016001400c811502121acc03f86ea803304940008011007a0e641d38f888017169c00584d300ed002e00a8011000206cc2dd80b300161704121814b04f2016c32086f30eae001c15440158022000446e4011800206cc0088d6f095e01f40f5813b002a4ae407c83b10bd2358c3458018802b00040d98011095e04942d4800b0a7603440a58077002701ec3b580668023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37957 : (runProg 6 (evenMask 217) (s37957,get4 s37957 0) p37957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z5868,(R u1 Z3 1)⟩,⟨(R Z984 u84 84),Z4242,(R (R Z7138 u44 44) u108 108),(R Z984 u84 84)⟩,⟨Z1751,(R Z4873 u72 72),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z5422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z141,Z3543,(R (R Z6376 u44 44) u108 108),Z141⟩,⟨Z1177,(R Z4470 u96 96),Z7364,Z1177⟩,⟨Z1924,Z5118,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z5526,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3787,Z6668,(R Z375 u16 16)⟩,⟨Z1358,(R Z4624 u103 103),Z7601,Z1358⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5212,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2968,Z5645,Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4031 u72 72),(R Z6974 u24 24),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R (R Z4791 u72 72) u84 84) u103 103),Z7771,(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z5301,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,(R Z5742 u96 96),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z6046,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z4282 u84 84) u103 103),Z7206,(R u29 Z1044 29)⟩,⟨Z1791,(R Z4895 u72 72),Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z5452,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R Z6450 u24 24),(R u65 Z227 65)⟩,⟨Z1198,(R Z4518 u96 96),Z7492,Z1198⟩,⟨Z1960,(R Z5141 u96 96),Z1960,Z1960⟩,⟨Z2778,Z5554,Z2778,Z2778⟩⟩,⟨⟨Z476,Z3861,(R Z6794 u24 24),Z476⟩,⟨Z1394,Z4667,(R Z7640 u24 24),Z1394⟩,⟨Z2161,(R Z5236 u96 96),Z2161,Z2161⟩,⟨Z2991,Z5670,Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),Z4142,(R (R Z7017 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4815 u72 72) u96 96),(R (R Z7823 u44 44) u108 108),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),(R (R Z5332 u84 84) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5777,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6118,(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),Z4334,(R (R Z7275 u44 44) u108 108),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5073 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z5471,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3654,Z6510,Z290⟩,⟨Z1304,(R Z4542 u96 96),(R (R Z7532 u44 44) u108 108),Z1304⟩,⟨Z1983,Z5162,Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u120 120),Z5586,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z505,Z3889,(R (R Z6832 u44 44) u108 108),Z505⟩,⟨Z1418,(R Z4751 u72 72),(R (R (R Z7668 u24 24) u44 44) u108 108),Z1418⟩,⟨(R Z2211 u44 44),(R Z5258 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3025,Z5700,Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4182,Z7059,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z4835 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),(R (R Z5363 u84 84) u96 96),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3255,Z5805,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R Z6206 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1139,Z4420,Z7327,Z1139⟩,⟨Z1863,Z5097,Z1863,Z1863⟩,⟨(R u56 Z2641 56),Z5497,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z310,Z3719,Z6584,Z310⟩,⟨Z1341,Z4588,(R Z7573 u24 24),Z1341⟩,⟨(R u56 Z2038 56),Z5192,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2895 49),Z5615,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4006 u72 72) u96 96),Z6874,(R u76 Z546 76)⟩,⟨(R u29 Z1473 29),(R (R Z4773 u72 72) u96 96),(R (R Z7712 u44 44) u108 108),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z5279,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R Z5722 u96 96),Z3045,Z3045⟩⟩,⟨⟨(R Z933 u84 84),(R Z4211 u96 96),Z7102,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4852 u72 72) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2476 80),(R Z5389 u84 84),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3274 64),(R Z5830 u103 103),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3331,Z5978,(R u1 Z10 1)⟩,⟨Z991,Z4248,(R (R Z7152 u44 44) u108 108),Z991⟩,⟨Z1756,(R (R Z4878 u72 72) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z5433,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z160,Z3572,(R Z6404 u24 24),Z160⟩,⟨Z1181,(R Z4482 u103 103),(R (R Z7370 u44 44) u108 108),Z1181⟩,⟨Z1940,Z5126,Z1940,Z1940⟩,⟨Z2731,(R Z5532 u96 96),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3800,Z6717,(R u1 Z408 1)⟩,⟨Z1367,(R Z4632 u103 103),Z7608,Z1367⟩,⟨(R u109 Z2110 109),Z5217,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,(R Z5653 u96 96),Z2975,Z2975⟩⟩,⟨⟨Z671,(R Z4042 u72 72),(R Z6978 u24 24),Z671⟩,⟨(R u93 Z1495 93),(R Z4799 u72 72),(R (R Z7778 u44 44) u108 108),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z5306,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z5750 u96 96),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,Z6060,(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),(R Z4293 u84 84),(R (R Z7220 u44 44) u108 108),(R u29 Z1057 29)⟩,⟨Z1811,(R Z4902 u72 72),Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R (R Z5456 u96 96) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3620,(R Z6458 u24 24),Z244⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z4523 u96 96) u103 103),(R Z7501 u24 24),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1964,(R Z5146 u96 96),Z1964,Z1964⟩,⟨(R Z2782 u120 120),(R Z5561 u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z3874,Z6801,(R Z481 u12 12)⟩,⟨Z1404,Z4686,(R Z7647 u24 24),Z1404⟩,⟨Z2179,Z5244,Z2179,Z2179⟩,⟨Z2995,Z5675,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z758 80),(R Z4148 u96 96),Z7023,(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R Z4821 u72 72),(R (R Z7828 u44 44) u108 108),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z5340 u84 84),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3201,Z5786,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6126,(R u65 Z66 65)⟩,⟨Z1122,Z4342,Z7309,Z1122⟩,⟨Z1837,(R Z5078 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z5476,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,Z6528,(R Z294 u72 72)⟩,⟨Z1315,(R Z4546 u96 96),(R (R Z7546 u44 44) u108 108),Z1315⟩,⟨Z1998,(R Z5169 u103 103),Z1998,Z1998⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5598 u96 96),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z525,(R Z3982 u72 72),Z6843,Z525⟩,⟨Z1426,(R Z4756 u72 72),(R Z7673 u24 24),Z1426⟩,⟨Z2230,(R Z5262 u96 96),Z2230,Z2230⟩,⟨Z3030,(R Z5708 u96 96),Z3030,Z3030⟩⟩,⟨⟨Z900,Z4187,Z7064,Z900⟩,⟨(R u29 Z1568 29),(R Z4839 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2397 45),(R (R Z5367 u84 84) u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3260 u128 128),Z5810,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R Z6246 u24 24),(R u1 Z104 1)⟩,⟨Z1144,(R Z4428 u96 96),(R Z7334 u24 24),Z1144⟩,⟨(R Z1868 u108 108),Z5102,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2652,Z5502,Z2652,Z2652⟩⟩,⟨⟨Z340,Z3735,(R (R Z6630 u44 44) u108 108),Z340⟩,⟨Z1345,Z4594,(R (R Z7581 u44 44) u108 108),Z1345⟩,⟨Z2043,(R (R Z5197 u84 84) u96 96),Z2043,Z2043⟩,⟨(R u113 Z2927 113),Z5622,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R Z4012 u72 72),Z6906,Z558⟩,⟨(R u29 Z1477 29),(R Z4777 u72 72),(R (R Z7716 u44 44) u108 108),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R Z5285 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,(R (R Z5726 u96 96) u103 103),Z3049,Z3049⟩⟩,⟨⟨Z942,Z4218,(R Z7109 u24 24),Z942⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4857 u72 72) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z5396 u84 84) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z5837 u103 103),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z5986,(R u65 Z19 65)⟩,⟨Z998,(R Z4254 u84 84),(R (R Z7156 u44 44) u108 108),Z998⟩,⟨Z1762,(R Z4883 u72 72),Z1762,Z1762⟩,⟨(R u49 Z2525 49),Z5440,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3582,Z6416,(R Z166 u12 12)⟩,⟨Z1186,Z4492,(R (R Z7378 u44 44) u108 108),Z1186⟩,⟨Z1947,Z5132,Z1947,Z1947⟩,⟨(R u56 Z2749 56),(R Z5536 u96 96),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R (R Z6724 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1374,(R Z4643 u103 103),(R (R Z7615 u44 44) u108 108),Z1374⟩,⟨(R u109 Z2122 109),Z5225,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2983,(R Z5658 u96 96),Z2983,Z2983⟩⟩,⟨⟨Z696,(R Z4047 u72 72),(R (R Z6985 u44 44) u108 108),Z696⟩,⟨(R u93 Z1499 93),(R Z4803 u72 72),(R (R Z7798 u44 44) u108 108),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R Z5313 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z5758,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z6078,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4302 u84 84),Z7240,(R u93 Z1082 93)⟩,⟨Z1815,(R Z5062 u96 96),Z1815,Z1815⟩,⟨Z2574,(R Z5461 u96 96),Z2574,Z2574⟩⟩,⟨⟨Z261,Z3637,(R Z6470 u24 24),Z261⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z4528 u96 96),(R Z7510 u24 24),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z1968,Z5151,Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z5567,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3879,(R (R Z6811 u44 44) u108 108),(R u76 Z489 76)⟩,⟨Z1409,Z4704,(R Z7655 u24 24),Z1409⟩,⟨(R Z2184 u108 108),Z5248,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,(R Z5682 u103 103),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z807 80),(R Z4159 u103 103),(R Z7041 u24 24),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),(R Z4826 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R Z5350 u84 84),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3206 u128 128),(R Z5791 u103 103),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R (R Z6142 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1128,Z4362,Z7314,Z1128⟩,⟨Z1847,(R Z5086 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z5483 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3683,(R (R Z6543 u44 44) u108 108),Z298⟩,⟨Z1327,(R Z4551 u96 96),(R (R Z7550 u44 44) u108 108),Z1327⟩,⟨Z2002,Z5180,Z2002,Z2002⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z5602 u96 96),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z3990 u72 72),Z6858,(R Z533 u12 12)⟩,⟨(R Z1439 u12 12),(R Z4762 u72 72),Z7688,(R Z1439 u12 12)⟩,⟨Z2235,(R Z5267 u96 96),Z2235,Z2235⟩,⟨Z3034,(R Z5712 u96 96),Z3034,Z3034⟩⟩,⟨⟨Z907,Z4194,(R (R Z7088 u44 44) u108 108),Z907⟩,⟨(R u93 Z1592 93),(R Z4843 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z5372 u84 84) u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z5817 u103 103),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z6268 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1148,(R Z4440 u103 103),(R Z7339 u24 24),Z1148⟩,⟨(R u45 Z1873 45),Z5106,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z5510 u96 96),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,(R (R Z6638 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,Z4612,(R (R Z7590 u44 44) u108 108),Z1350⟩,⟨(R u56 Z2047 56),(R Z5201 u84 84),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2939 113),(R Z5627 u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4019 u72 72) u103 103),(R Z6947 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1483 29),(R Z4782 u72 72),(R (R Z7748 u44 44) u108 108),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z5290 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R (R Z5731 u96 96) u103 103),Z3054,Z3054⟩⟩,⟨⟨Z954,(R Z4223 u103 103),(R Z7113 u24 24),Z954⟩,⟨Z1712,(R Z4861 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z5409 u84 84),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z5846,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,Z6008,(R u65 Z23 65)⟩,⟨Z1005,(R Z4268 u84 84),Z7175,Z1005⟩,⟨Z1773,(R Z4889 u72 72),Z1773,Z1773⟩,⟨(R u49 Z2531 49),(R Z5446 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3594,Z6428,(R (R Z190 u72 72) u84 84)⟩,⟨Z1194,(R Z4513 u96 96),Z7383,Z1194⟩,⟨Z1953,Z5137,Z1953,Z1953⟩,⟨Z2768,(R Z5541 u96 96),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3847,(R Z6736 u24 24),Z455⟩,⟨Z1383,(R Z4648 u103 103),(R (R (R Z7636 u24 24) u44 44) u108 108),Z1383⟩,⟨Z2156,Z5230,Z2156,Z2156⟩,⟨Z2987,Z5663,Z2987,Z2987⟩⟩,⟨⟨Z722,Z4124,(R (R Z7009 u44 44) u108 108),Z722⟩,⟨(R u29 Z1503 29),(R Z4810 u72 72),(R (R Z7818 u44 44) u108 108),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),(R Z5326 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5763 u103 103),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,Z6088,(R u1 Z40 1)⟩,⟨Z1095,(R Z4312 u84 84),(R (R Z7265 u44 44) u108 108),Z1095⟩,⟨Z1821,Z5067,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z5465 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3644,Z6498,Z270⟩,⟨(R u93 Z1286 93),(R Z4533 u96 96),Z7519,(R u93 Z1286 93)⟩,⟨Z1973,Z5156,Z1973,Z1973⟩,⟨(R u56 Z2797 56),Z5578,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u76 Z499 76),Z3883,(R Z6821 u24 24),(R u76 Z499 76)⟩,⟨Z1413,Z4726,(R Z7662 u24 24),Z1413⟩,⟨(R Z2188 u108 108),Z5253,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z5688,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4172,Z7055,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z4830 u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z5358 u84 84),Z2382,Z2382⟩,⟨Z3211,Z5797,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z6158,(R u1 Z90 1)⟩,⟨Z1134,(R Z4380 u96 96),Z7323,Z1134⟩,⟨Z1854,Z5090,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z5489,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z304,Z3708,Z6556,Z304⟩,⟨Z1332,(R Z4560 u103 103),(R Z7569 u24 24),Z1332⟩,⟨Z2034,Z5185,Z2034,Z2034⟩,⟨(R u56 Z2852 56),(R Z5607 u96 96),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z542 76),(R Z3998 u72 72),(R (R Z6866 u44 44) u108 108),(R u76 Z542 76)⟩,⟨(R u76 Z1455 76),(R Z4767 u72 72),(R (R Z7705 u44 44) u108 108),(R u76 Z1455 76)⟩,⟨(R Z2239 u108 108),Z5274,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,(R (R Z5717 u96 96) u103 103),Z3041,Z3041⟩⟩,⟨⟨Z928,Z4203,Z7098,Z928⟩,⟨(R Z1604 u96 96),(R Z4848 u72 72),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2433 u103 103),(R Z5381 u84 84),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 Z3270 64),(R Z5825 u103 103),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z6358,(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),Z4452,(R (R Z7355 u44 44) u108 108),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),Z5113,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5521 u96 96),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z354,Z3763,(R (R Z6648 u44 44) u108 108),Z354⟩,⟨Z1354,Z4616,Z7597,Z1354⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5206 u84 84),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2958,Z5633,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4026 u72 72),(R Z6959 u24 24),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z4786 u72 72) u84 84),(R (R Z7752 u44 44) u108 108),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5295,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,(R Z5737 u96 96),Z3061,Z3061⟩⟩,⟨⟨Z979,Z4231,(R (R Z7121 u44 44) u108 108),Z979⟩,⟨Z1736,(R Z4867 u72 72),Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R Z5416 u84 84),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z5861,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z5872,(R u1 Z5 1)⟩,⟨(R Z985 u84 84),Z4243,(R (R Z7145 u44 44) u108 108),(R Z985 u84 84)⟩,⟨Z1752,(R Z4874 u72 72),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z5426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z147,Z3564,Z6378,Z147⟩,⟨Z1178,(R Z4471 u96 96),Z7365,Z1178⟩,⟨Z1931,Z5121,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z5527,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3793,Z6676,(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,(R Z4627 u103 103),(R (R Z7605 u44 44) u108 108),Z1359⟩,⟨(R (R Z2082 u72 72) u120 120),Z5213,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2969,Z5646,Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4032 u72 72),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4796 u72 72) u84 84),Z7774,(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z5302,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,(R Z5744 u96 96),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z6052,(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),(R (R Z4283 u84 84) u103 103),(R (R Z7208 u44 44) u108 108),(R u29 Z1050 29)⟩,⟨Z1799,(R Z4896 u72 72),Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z5453,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z6451 u24 24),(R u65 Z232 65)⟩,⟨Z1199,(R Z4519 u96 96),(R (R Z7494 u44 44) u108 108),Z1199⟩,⟨Z1961,(R Z5142 u96 96),Z1961,Z1961⟩,⟨Z2779,Z5556,Z2779,Z2779⟩⟩,⟨⟨Z478,Z3866,Z6795,Z478⟩,⟨Z1395,Z4670,(R Z7641 u24 24),Z1395⟩,⟨Z2170,Z5237,Z2170,Z2170⟩,⟨Z2992,Z5671,Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),Z4144,(R (R Z7019 u44 44) u108 108),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),(R Z4817 u72 72),(R (R Z7824 u44 44) u108 108),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z5335 u84 84),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z5780,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z6120,(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),Z4336,(R (R Z7276 u44 44) u108 108),(R Z1118 u24 24)⟩,⟨Z1830,(R Z5074 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z5472,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3671,Z6512,Z291⟩,⟨Z1307,(R Z4543 u96 96),Z7535,Z1307⟩,⟨Z1984,Z5163,Z1984,Z1984⟩,⟨(R Z2835 u120 120),Z5588,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z510,(R Z3978 u72 72),Z6833,Z510⟩,⟨Z1420,(R (R Z4752 u72 72) u84 84),(R (R (R Z7669 u24 24) u44 44) u108 108),Z1420⟩,⟨(R Z2212 u44 44),(R Z5259 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3026,Z5701,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4183,Z7060,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z4836 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),(R (R Z5364 u84 84) u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3256,Z5806,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R (R Z6208 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1140,Z4422,Z7328,Z1140⟩,⟨(R Z1865 u108 108),Z5099,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2645 56),Z5498,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z314,Z3721,Z6594,Z314⟩,⟨Z1342,(R Z4590 u103 103),(R Z7575 u24 24),Z1342⟩,⟨Z2039,(R Z5194 u84 84),Z2039,Z2039⟩,⟨(R u49 Z2901 49),Z5616,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4007 u72 72) u96 96),(R Z6889 u24 24),(R u76 Z547 76)⟩,⟨(R u29 Z1474 29),(R Z4774 u72 72),(R (R Z7713 u44 44) u108 108),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z5282,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3046,(R Z5723 u96 96),Z3046,Z3046⟩⟩,⟨⟨Z934,(R Z4212 u96 96),Z7103,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4853 u72 72) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5392 u84 84) u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z5831 u103 103),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,Z5980,(R u1 Z11 1)⟩,⟨Z992,Z4250,(R (R Z7153 u44 44) u108 108),Z992⟩,⟨Z1759,(R (R Z4880 u72 72) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z5434,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3574,Z6406,(R Z162 u12 12)⟩,⟨Z1182,(R Z4483 u103 103),Z7371,Z1182⟩,⟨Z1943,(R Z5127 u96 96),Z1943,Z1943⟩,⟨Z2734,(R Z5533 u96 96),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),Z3813,Z6718,(R u1 Z420 1)⟩,⟨Z1368,(R Z4638 u103 103),(R (R Z7612 u44 44) u108 108),Z1368⟩,⟨(R u109 Z2115 109),Z5219,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,(R Z5654 u96 96),Z2976,Z2976⟩⟩,⟨⟨(R Z692 u16 16),(R Z4043 u72 72),(R Z6979 u24 24),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4800 u72 72),(R (R Z7779 u44 44) u108 108),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5310,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3100 u128 128),(R Z5751 u96 96),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,Z6071,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z4294 u84 84),(R Z7227 u24 24),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z4903 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z5457 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3632,(R Z6460 u24 24),Z247⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4524 u96 96) u103 103),(R Z7503 u24 24),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1965,(R Z5147 u96 96),Z1965,Z1965⟩,⟨(R Z2783 u120 120),(R Z5563 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3875,(R Z6806 u24 24),(R Z483 u12 12)⟩,⟨Z1406,Z4699,(R Z7652 u24 24),Z1406⟩,⟨Z2180,Z5245,Z2180,Z2180⟩,⟨Z2996,Z5677,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z759 80),Z4154,Z7027,(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z4823 u72 72),(R (R Z7830 u44 44) u108 108),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R (R Z5341 u84 84) u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3202,Z5787,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z6130,(R u65 Z67 65)⟩,⟨Z1124,Z4351,Z7310,Z1124⟩,⟨(R Z1839 u44 44),(R Z5079 u84 84),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2604 113),Z5478,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3679,Z6540,(R Z295 u72 72)⟩,⟨Z1321,(R Z4547 u96 96),(R (R Z7547 u44 44) u108 108),Z1321⟩,⟨Z1999,(R Z5171 u103 103),Z1999,Z1999⟩,⟨(R u56 Z2841 56),(R Z5599 u96 96),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z528,(R Z3983 u72 72),(R (R Z6849 u44 44) u108 108),Z528⟩,⟨Z1428,(R (R Z4757 u72 72) u96 96),(R Z7674 u24 24),Z1428⟩,⟨Z2231,(R Z5263 u96 96),Z2231,Z2231⟩,⟨Z3031,(R (R Z5709 u96 96) u103 103),Z3031,Z3031⟩⟩,⟨⟨Z901,Z4188,Z7066,Z901⟩,⟨(R u29 Z1569 29),(R Z4840 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R (R Z5368 u84 84) u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),Z5814,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z6248 u24 24),(R u65 Z115 65)⟩,⟨Z1145,Z4434,(R Z7335 u24 24),Z1145⟩,⟨(R Z1869 u108 108),Z5103,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2662,Z5507,Z2662,Z2662⟩⟩,⟨⟨Z343,Z3737,(R (R Z6632 u44 44) u108 108),Z343⟩,⟨Z1347,Z4603,Z7582,Z1347⟩,⟨(R u56 Z2044 56),(R Z5198 u84 84),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),Z5623,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R Z4015 u72 72),(R (R Z6910 u44 44) u108 108),Z564⟩,⟨(R u29 Z1478 29),(R Z4778 u72 72),(R (R Z7734 u44 44) u108 108),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),(R Z5286 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3050,(R (R Z5727 u96 96) u103 103),Z3050,Z3050⟩⟩,⟨⟨Z943,Z4219,(R Z7110 u24 24),Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4858 u72 72) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5398 u84 84),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z5841,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R (R Z6002 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z999,(R Z4258 u84 84),Z7158,Z999⟩,⟨Z1763,(R Z4886 u72 72),Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z5442,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3583,(R (R Z6422 u44 44) u108 108),(R Z167 u12 12)⟩,⟨Z1187,Z4496,(R (R Z7379 u44 44) u108 108),Z1187⟩,⟨Z1948,Z5133,Z1948,Z1948⟩,⟨(R u56 Z2750 56),(R Z5537 u96 96),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z6725,(R u65 Z446 65)⟩,⟨Z1380,(R Z4644 u103 103),(R (R Z7616 u44 44) u108 108),Z1380⟩,⟨Z2133,(R Z5227 u103 103),Z2133,Z2133⟩,⟨Z2984,(R Z5660 u96 96),Z2984,Z2984⟩⟩,⟨⟨(R u80 Z708 80),(R Z4048 u72 72),Z6989,(R u80 Z708 80)⟩,⟨Z1500,(R (R Z4805 u72 72) u103 103),(R (R Z7799 u44 44) u108 108),Z1500⟩,⟨(R u45 Z2331 45),(R (R Z5316 u84 84) u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z5759,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,Z6080,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4306 u84 84),(R (R Z7241 u44 44) u108 108),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5063,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R Z5462 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z262,Z3639,(R Z6472 u24 24),Z262⟩,⟨Z1254,(R Z4530 u96 96),(R (R Z7515 u44 44) u108 108),Z1254⟩,⟨Z1969,Z5152,Z1969,Z1969⟩,⟨Z2787,Z5574,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z496 76),Z3880,Z6812,(R u76 Z496 76)⟩,⟨Z1410,Z4707,(R Z7656 u24 24),Z1410⟩,⟨(R Z2185 u108 108),(R Z5250 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3005,(R Z5684 u103 103),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4160 u103 103),Z7042,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z4827 u72 72) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R (R Z5352 u84 84) u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3207 u128 128),(R Z5793 u103 103),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6148,(R u65 Z71 65)⟩,⟨Z1131,Z4363,Z7318,Z1131⟩,⟨Z1848,(R Z5087 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z5485 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3684,(R (R Z6544 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1328,(R Z4552 u96 96),Z7552,Z1328⟩,⟨Z2030,Z5181,Z2030,Z2030⟩,⟨(R u56 Z2846 56),(R Z5603 u96 96),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3991 u72 72),(R (R Z6863 u44 44) u108 108),(R Z536 u12 12)⟩,⟨(R u76 Z1442 76),(R Z4763 u72 72),Z7689,(R u76 Z1442 76)⟩,⟨(R Z2236 u108 108),Z5268,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,(R Z5714 u96 96),Z3035,Z3035⟩⟩,⟨⟨Z908,Z4195,Z7089,Z908⟩,⟨(R u93 Z1593 93),(R Z4844 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),(R (R Z5374 u84 84) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3267 64),(R Z5820 u103 103),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,Z6350,(R u65 Z125 65)⟩,⟨Z1160,Z4442,(R Z7341 u24 24),Z1160⟩,⟨(R u45 Z1880 45),Z5109,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z5511,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,(R (R Z6640 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,Z4613,Z7591,Z1351⟩,⟨(R u56 Z2049 56),(R Z5202 u84 84),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2942,(R Z5629 u103 103),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4020 u72 72) u103 103),Z6950,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1484 93),(R Z4783 u72 72),(R (R Z7749 u44 44) u108 108),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R Z5291 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,(R Z5733 u96 96),Z3056,Z3056⟩⟩,⟨⟨Z959,Z4226,(R Z7114 u24 24),Z959⟩,⟨Z1723,(R Z4863 u72 72),Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z5410 u84 84),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z5852,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6012,(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4270 u84 84) u96 96),(R Z7176 u24 24),Z1009⟩,⟨Z1774,(R Z4891 u72 72),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z5448,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3595,Z6432,Z194⟩,⟨Z1195,(R Z4514 u96 96),(R Z7489 u24 24),Z1195⟩,⟨Z1954,(R Z5138 u96 96),Z1954,Z1954⟩,⟨Z2769,Z5544,Z2769,Z2769⟩⟩,⟨⟨Z459,Z3854,(R (R Z6741 u44 44) u108 108),Z459⟩,⟨Z1384,Z4655,(R Z7637 u24 24),Z1384⟩,⟨(R Z2157 u44 44),Z5232,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2988,(R Z5664 u103 103),Z2988,Z2988⟩⟩,⟨⟨Z724,(R Z4126 u84 84),Z7010,Z724⟩,⟨(R u29 Z1504 29),(R Z4811 u72 72),(R (R Z7819 u44 44) u108 108),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z5328 u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5765 u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z6094,(R u1 Z42 1)⟩,⟨Z1101,Z4318,(R (R Z7272 u44 44) u108 108),Z1101⟩,⟨Z1822,Z5070,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z5467,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z272,Z3647,Z6503,Z272⟩,⟨(R u93 Z1287 93),(R Z4534 u96 96),Z7522,(R u93 Z1287 93)⟩,⟨Z1974,(R Z5157 u103 103),Z1974,Z1974⟩,⟨Z2807,Z5579,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z500 76),Z3884,(R (R (R Z6822 u24 24) u44 44) u108 108),(R u76 Z500 76)⟩,⟨Z1414,Z4730,(R Z7663 u24 24),Z1414⟩,⟨Z2189,Z5255,Z2189,Z2189⟩,⟨Z3017,Z5691,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4178,(R Z7056 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z4831 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z5360 u84 84),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3216 64),Z5800,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,Z6162,(R u1 Z91 1)⟩,⟨Z1135,(R Z4391 u103 103),Z7324,Z1135⟩,⟨Z1856,(R Z5091 u96 96),Z1856,Z1856⟩,⟨Z2626,Z5491,Z2626,Z2626⟩⟩,⟨⟨Z305,Z3710,(R (R Z6574 u44 44) u108 108),Z305⟩,⟨Z1335,Z4579,(R Z7570 u24 24),Z1335⟩,⟨Z2035,Z5186,Z2035,Z2035⟩,⟨(R u64 (R u56 Z2854 56) 64),Z5608,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4001 u72 72),(R (R Z6867 u44 44) u108 108),(R u76 Z543 76)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z4768 u72 72) u84 84),Z7706,(R (R Z1461 u84 84) u96 96)⟩,⟨(R Z2240 u108 108),Z5275,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,(R Z5718 u96 96),Z3042,Z3042⟩⟩,⟨⟨(R Z930 u84 84),Z4206,Z7099,(R Z930 u84 84)⟩,⟨(R u64 Z1613 64),(R (R Z4849 u72 72) u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2435,(R Z5385 u84 84),Z2435,Z2435⟩,⟨(R u64 Z3271 64),(R Z5826 u103 103),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z6366,(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),Z4462,Z7356,(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z5522,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z3765,Z6656,Z357⟩,⟨Z1355,Z4618,(R (R Z7598 u44 44) u108 108),Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5207 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2962,Z5636,Z2962,Z2962⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4027 u72 72),Z6963,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z4787 u72 72) u84 84),Z7754,(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5296,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3065 64),(R Z5738 u96 96),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z980,Z4232,Z7128,Z980⟩,⟨Z1737,(R (R Z4868 u72 72) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z5417 u84 84),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z5862,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z5974,(R u1 Z8 1)⟩,⟨(R Z986 u84 84),Z4246,Z7148,(R Z986 u84 84)⟩,⟨Z1753,(R Z4875 u72 72),Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z5431,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z148,Z3566,Z6386,Z148⟩,⟨Z1179,(R Z4472 u96 96),Z7366,Z1179⟩,⟨Z1936,Z5122,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z5529,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3794,Z6680,(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,(R Z4628 u103 103),Z7606,Z1360⟩,⟨Z2083,Z5215,Z2083,Z2083⟩,⟨Z2972,Z5650,Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4038 u72 72),(R Z6976 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4797 u72 72) u84 84),(R (R Z7776 u44 44) u108 108),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z5304,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,(R Z5745 u96 96),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3392,(R Z6055 u24 24),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),(R (R Z4284 u84 84) u103 103),Z7210,(R u29 Z1051 29)⟩,⟨Z1800,(R Z4897 u72 72),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z5454 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z6452 u24 24),(R u65 Z233 65)⟩,⟨Z1200,(R Z4520 u96 96),Z7495,Z1200⟩,⟨Z1962,(R Z5143 u96 96),Z1962,Z1962⟩,⟨Z2780,Z5557,Z2780,Z2780⟩⟩,⟨⟨Z479,Z3868,(R (R Z6799 u44 44) u108 108),Z479⟩,⟨Z1401,Z4675,(R Z7643 u24 24),Z1401⟩,⟨Z2171,Z5241,Z2171,Z2171⟩,⟨Z2993,(R Z5672 u103 103),Z2993,Z2993⟩⟩,⟨⟨Z750,(R Z4146 u96 96),(R (R Z7020 u44 44) u108 108),Z750⟩,⟨(R u29 Z1509 29),(R (R Z4818 u72 72) u103 103),(R (R Z7825 u44 44) u108 108),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z5338 u84 84),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3169 64),Z5781,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R Z6122 u24 24),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R Z4338 u103 103),Z7307,(R Z1119 u24 24)⟩,⟨Z1831,(R Z5076 u84 84),Z1831,Z1831⟩,⟨Z2600,(R Z5473 u103 103),Z2600,Z2600⟩⟩,⟨⟨Z292,Z3672,Z6516,Z292⟩,⟨Z1309,(R Z4544 u96 96),Z7536,Z1309⟩,⟨Z1987,Z5164,Z1987,Z1987⟩,⟨(R (R Z2836 u103 103) u120 120),Z5593,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R Z3979 u72 72),Z6834,Z512⟩,⟨Z1422,(R Z4754 u72 72),(R (R (R Z7670 u24 24) u44 44) u108 108),Z1422⟩,⟨Z2215,(R (R Z5260 u96 96) u103 103),Z2215,Z2215⟩,⟨Z3028,Z5705,Z3028,Z3028⟩⟩,⟨⟨Z883,Z4184,(R (R Z7061 u44 44) u108 108),Z883⟩,⟨(R u29 Z1566 29),(R Z4837 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z5365 u84 84) u96 96) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),Z5808,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3500,Z6238,(R u1 Z102 1)⟩,⟨Z1142,(R Z4426 u96 96),(R Z7332 u24 24),Z1142⟩,⟨(R Z1866 u108 108),Z5100,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2646 56),Z5500,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z315,Z3724,(R (R Z6602 u44 44) u108 108),Z315⟩,⟨Z1343,(R Z4591 u103 103),(R Z7576 u24 24),Z1343⟩,⟨(R u56 Z2040 56),(R Z5195 u84 84),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2916,Z5619,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4008 u72 72) u96 96),Z6890,(R u76 Z548 76)⟩,⟨(R u29 Z1475 29),(R Z4775 u72 72),(R (R Z7714 u44 44) u108 108),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z5283,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3047,(R Z5724 u96 96),Z3047,Z3047⟩⟩,⟨⟨Z936,Z4214,(R Z7107 u24 24),Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4854 u72 72) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z5394 u84 84) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3276 64),(R Z5835 u103 103),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R Z5982 u24 24),(R u1 Z15 1)⟩,⟨Z993,Z4251,(R (R Z7154 u44 44) u108 108),Z993⟩,⟨Z1760,(R (R Z4881 u72 72) u103 103),Z1760,Z1760⟩,⟨Z2522,Z5437,Z2522,Z2522⟩⟩,⟨⟨(R Z163 u12 12),Z3575,Z6412,(R Z163 u12 12)⟩,⟨Z1183,(R Z4484 u103 103),Z7372,Z1183⟩,⟨Z1945,Z5128,Z1945,Z1945⟩,⟨(R u56 Z2747 56),(R (R Z5534 u96 96) u103 103),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u1 Z421 1),Z3823,(R Z6719 u24 24),(R u1 Z421 1)⟩,⟨Z1369,(R Z4639 u103 103),(R (R Z7613 u44 44) u108 108),Z1369⟩,⟨(R u109 Z2116 109),Z5221,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R (R Z5655 u96 96) u103 103),Z2978,Z2978⟩⟩,⟨⟨(R Z694 u16 16),(R Z4044 u72 72),Z6983,(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R Z4801 u72 72),(R (R Z7780 u44 44) u108 108),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5311,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z5752 u96 96),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,(R (R Z6074 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4295 u84 84),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z5057 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z5458 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z3633,(R (R (R Z6466 u24 24) u44 44) u108 108),Z249⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z4526 u96 96),(R (R (R Z7505 u24 24) u44 44) u108 108),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z1966,Z5148,Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R Z5564 u103 103),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z486 76),Z3877,Z6807,(R u76 Z486 76)⟩,⟨Z1407,Z4702,(R (R (R Z7653 u24 24) u44 44) u108 108),Z1407⟩,⟨Z2182,Z5246,Z2182,Z2182⟩,⟨Z2997,Z5678,Z2997,Z2997⟩⟩,⟨⟨Z776,Z4155,Z7039,Z776⟩,⟨(R u93 Z1533 93),(R Z4824 u72 72),Z7833,(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z5347 u84 84),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3204,Z5788,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z6132,(R u65 Z68 65)⟩,⟨Z1125,Z4352,Z7312,Z1125⟩,⟨(R Z1843 u44 44),(R Z5083 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2605 113),Z5480,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3680,(R (R Z6541 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1322,(R Z4548 u96 96),(R (R Z7548 u44 44) u108 108),Z1322⟩,⟨Z2000,Z5173,Z2000,Z2000⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z5600 u96 96) u103 103),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z529,(R (R Z3986 u72 72) u84 84),(R (R Z6856 u44 44) u108 108),Z529⟩,⟨Z1431,(R Z4758 u72 72),(R Z7678 u24 24),Z1431⟩,⟨Z2232,(R Z5265 u96 96),Z2232,Z2232⟩,⟨Z3032,(R Z5710 u96 96),Z3032,Z3032⟩⟩,⟨⟨Z905,(R Z4190 u84 84),Z7082,Z905⟩,⟨(R u93 Z1590 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z5370 u84 84) u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z5815,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,Z6260,(R u65 Z116 65)⟩,⟨Z1146,(R Z4438 u103 103),(R (R (R Z7336 u24 24) u44 44) u108 108),Z1146⟩,⟨(R Z1870 u108 108),(R Z5104 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2668,Z5508,Z2668,Z2668⟩⟩,⟨⟨(R Z347 u72 72),Z3738,(R (R Z6634 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1348,Z4604,Z7583,Z1348⟩,⟨Z2045,(R Z5199 u84 84),Z2045,Z2045⟩,⟨(R u113 Z2933 113),Z5624,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4016 u72 72),(R Z6920 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1480 29),(R Z4779 u72 72),(R (R Z7741 u44 44) u108 108),(R u29 Z1480 29)⟩,⟨(R u45 Z2310 45),(R Z5287 u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3051,(R (R Z5729 u96 96) u103 103),Z3051,Z3051⟩⟩,⟨⟨Z945,Z4220,(R (R (R Z7111 u24 24) u44 44) u108 108),Z945⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5401 u84 84),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),Z5844,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R (R Z6004 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1003,(R Z4262 u84 84),Z7159,Z1003⟩,⟨Z1765,(R Z4887 u72 72),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z5443 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3589,(R (R Z6424 u44 44) u108 108),(R u76 Z176 76)⟩,⟨Z1190,Z4506,(R (R Z7380 u44 44) u108 108),Z1190⟩,⟨Z1950,Z5135,Z1950,Z1950⟩,⟨Z2754,(R Z5539 u96 96),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3833,Z6734,(R u65 Z447 65)⟩,⟨Z1381,(R Z4646 u103 103),Z7618,Z1381⟩,⟨Z2136,Z5228,Z2136,Z2136⟩,⟨Z2985,(R Z5661 u96 96),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z711 80),Z4122,(R (R Z6994 u44 44) u108 108),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R Z4807 u72 72),(R (R Z7800 u44 44) u108 108),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),(R Z5318 u84 84),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5760,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z6084,(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R Z4308 u84 84),(R (R Z7250 u44 44) u108 108),(R u93 Z1088 93)⟩,⟨Z1818,Z5064,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z5463 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z3641,(R Z6476 u24 24),Z263⟩,⟨(R u29 Z1255 29),(R Z4531 u96 96),Z7516,(R u29 Z1255 29)⟩,⟨Z1971,Z5154,Z1971,Z1971⟩,⟨(R u56 Z2795 56),Z5575,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u76 Z497 76),Z3881,Z6813,(R u76 Z497 76)⟩,⟨Z1411,Z4708,(R (R (R Z7660 u24 24) u44 44) u108 108),Z1411⟩,⟨(R Z2186 u108 108),Z5251,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3006,(R Z5685 u103 103),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4170,Z7044,(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1552 u96 96),(R Z4828 u72 72),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2364 109),(R Z5354 u84 84),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3208 u128 128),(R Z5794 u103 103),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z6154,Z88⟩,⟨Z1132,(R Z4378 u96 96),(R Z7320 u24 24),Z1132⟩,⟨Z1850,Z5088,Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R Z5486 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3688,Z6548,Z300⟩,⟨Z1329,Z4556,(R Z7567 u24 24),Z1329⟩,⟨Z2032,Z5182,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z5605 u96 96),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u76 Z539 76),(R Z3994 u72 72),(R (R Z6864 u44 44) u108 108),(R u76 Z539 76)⟩,⟨Z1443,(R Z4765 u72 72),(R (R Z7690 u44 44) u108 108),Z1443⟩,⟨(R Z2237 u108 108),(R Z5269 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3037,(R Z5715 u96 96),Z3037,Z3037⟩⟩,⟨⟨Z926,Z4199,(R Z7095 u24 24),Z926⟩,⟨(R u93 Z1594 93),(R Z4846 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),(R Z5377 u84 84),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3268 64),(R Z5821 u103 103),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z6353 u24 24),(R u65 Z126 65)⟩,⟨Z1167,Z4446,(R (R Z7346 u44 44) u108 108),Z1167⟩,⟨(R u45 Z1885 45),Z5110,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2678 u84 84),Z5512,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3759,(R (R Z6642 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1352,Z4614,Z7592,Z1352⟩,⟨(R u56 Z2050 56),(R Z5203 u84 84),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,(R Z5630 u103 103),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4022 u72 72),(R (R Z6952 u44 44) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1485 93),(R (R Z4784 u72 72) u84 84),(R (R Z7750 u44 44) u108 108),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5292,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3057 64),(R Z5735 u96 96),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z960,Z4227,Z7119,Z960⟩,⟨Z1734,(R Z4865 u72 72),Z1734,Z1734⟩,⟨(R u113 Z2510 113),(R Z5411 u84 84),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3287 64),Z5855,(R u64 Z3287 64),(R u64 Z3287 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z6030,(R u65 Z25 65)⟩,⟨(R Z1012 u24 24),(R (R Z4272 u84 84) u96 96),(R (R Z7181 u44 44) u108 108),(R Z1012 u24 24)⟩,⟨Z1788,(R Z4892 u72 72),Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z5449,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,Z6436,(R u1 Z195 1)⟩,⟨Z1196,(R Z4515 u96 96),Z7490,Z1196⟩,⟨Z1956,(R Z5139 u96 96),Z1956,Z1956⟩,⟨Z2770,Z5546,Z2770,Z2770⟩⟩,⟨⟨Z465,Z3856,Z6742,Z465⟩,⟨Z1386,Z4656,(R Z7638 u24 24),Z1386⟩,⟨(R Z2158 u44 44),Z5233,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2989,Z5667,Z2989,Z2989⟩⟩,⟨⟨(R Z745 u16 16),Z4130,Z7011,(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4812 u72 72),(R (R Z7820 u44 44) u108 108),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R (R Z5329 u84 84) u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5766 u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,Z6106,(R u1 Z43 1)⟩,⟨Z1114,Z4322,(R (R Z7273 u44 44) u108 108),Z1114⟩,⟨Z1824,Z5071,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z5468,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3649,(R (R Z6506 u44 44) u108 108),Z281⟩,⟨(R u93 Z1292 93),(R Z4535 u96 96),(R (R Z7524 u44 44) u108 108),(R u93 Z1292 93)⟩,⟨Z1975,Z5159,Z1975,Z1975⟩,⟨Z2828,Z5580,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z501 76),Z3885,(R Z6823 u24 24),(R u76 Z501 76)⟩,⟨Z1415,Z4731,(R Z7665 u24 24),Z1415⟩,⟨Z2209,Z5256,Z2209,Z2209⟩,⟨Z3018,Z5696,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4179,Z7057,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z4832 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z5361 u84 84),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,Z5801,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R Z6187 u24 24),(R u1 Z92 1)⟩,⟨Z1136,(R Z4392 u103 103),(R (R Z7325 u44 44) u108 108),Z1136⟩,⟨Z1857,Z5092,Z1857,Z1857⟩,⟨Z2628,Z5493,Z2628,Z2628⟩⟩,⟨⟨Z308,Z3715,(R (R Z6576 u44 44) u108 108),Z308⟩,⟨Z1336,Z4582,(R (R (R Z7571 u24 24) u44 44) u108 108),Z1336⟩,⟨(R u56 Z2036 56),Z5190,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z5609 u103 103),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4002 u72 72),Z6869,(R u76 Z544 76)⟩,⟨(R u29 Z1468 29),(R Z4769 u72 72),Z7708,(R u29 Z1468 29)⟩,⟨Z2241,Z5276,Z2241,Z2241⟩,⟨Z3043,(R Z5719 u96 96),Z3043,Z3043⟩⟩,⟨⟨(R Z931 u84 84),Z4207,(R (R Z7100 u44 44) u108 108),(R Z931 u84 84)⟩,⟨(R u64 Z1619 64),(R (R Z4850 u72 72) u96 96),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5387 u84 84),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z5827 u103 103),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z6368,(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z4468,Z7357,(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5116 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z5523,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3767,Z6660,Z360⟩,⟨Z1356,Z4620,Z7599,Z1356⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5210,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2964,Z5641,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4028 u72 72),(R Z6971 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R (R Z4788 u72 72) u84 84) u96 96),Z7760,(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5297,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R Z5740 u96 96),Z3067,Z3067⟩⟩,⟨⟨Z982,Z4235,(R (R Z7130 u44 44) u108 108),Z982⟩,⟨Z1749,(R Z4870 u72 72),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z5419,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,Z5866,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z5976,(R u1 Z9 1)⟩,⟨Z988,Z4247,Z7150,Z988⟩,⟨Z1755,(R (R Z4877 u72 72) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z5432 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z153,Z3570,(R Z6402 u24 24),Z153⟩,⟨Z1180,Z4478,Z7368,Z1180⟩,⟨Z1937,Z5124,Z1937,Z1937⟩,⟨(R u113 Z2726 113),Z5530,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3799,Z6694,(R (R Z379 u16 16) u24 24)⟩,⟨Z1363,(R Z4631 u103 103),Z7607,Z1363⟩,⟨(R u45 Z2084 45),Z5216,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,Z5652,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4039 u72 72),(R Z6977 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z4798 u72 72) u84 84),(R (R Z7777 u44 44) u108 108),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5305,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z5746 u96 96),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,Z6058,(R u65 Z30 65)⟩,⟨(R u29 Z1056 29),(R Z4286 u84 84),(R Z7215 u24 24),(R u29 Z1056 29)⟩,⟨Z1801,(R Z4901 u72 72),Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R Z5455 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R Z6456 u24 24),(R u65 Z239 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4522 u96 96) u103 103),Z7496,(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z1963,(R Z5145 u96 96),Z1963,Z1963⟩,⟨(R Z2781 u120 120),(R Z5560 u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),Z3873,Z6800,(R Z480 u12 12)⟩,⟨Z1402,Z4676,(R (R (R Z7645 u24 24) u44 44) u108 108),Z1402⟩,⟨Z2172,Z5242,Z2172,Z2172⟩,⟨Z2994,Z5674,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z755 80),(R Z4147 u96 96),Z7022,(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R Z4820 u72 72),(R (R Z7827 u44 44) u108 108),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R Z5339 u84 84),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z5782,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R Z6124 u24 24),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R Z4339 u103 103),(R Z7308 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,(R (R Z5077 u84 84) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z5475,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3675,Z6518,Z293⟩,⟨Z1310,(R Z4545 u96 96),(R (R Z7539 u44 44) u108 108),Z1310⟩,⟨Z1996,(R Z5166 u103 103),Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u120 120),Z5596,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z524,(R Z3980 u72 72),(R (R Z6841 u44 44) u108 108),Z524⟩,⟨Z1424,(R Z4755 u72 72),(R (R (R Z7671 u24 24) u44 44) u108 108),Z1424⟩,⟨Z2229,(R Z5261 u96 96),Z2229,Z2229⟩,⟨Z3029,Z5707,Z3029,Z3029⟩⟩,⟨⟨Z894,Z4186,Z7062,Z894⟩,⟨(R u29 Z1567 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2396 45),(R (R Z5366 u84 84) u96 96),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3259 u128 128),Z5809,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,Z6242,(R u1 Z103 1)⟩,⟨Z1143,(R Z4427 u96 96),(R Z7333 u24 24),Z1143⟩,⟨Z1867,Z5101,Z1867,Z1867⟩,⟨(R u56 Z2647 56),Z5501,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z320,Z3733,(R (R Z6604 u44 44) u108 108),Z320⟩,⟨Z1344,(R Z4592 u103 103),Z7580,Z1344⟩,⟨(R u56 Z2042 56),(R Z5196 u84 84),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),Z5620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4011 u72 72),(R Z6905 u24 24),Z554⟩,⟨(R u29 Z1476 29),(R (R Z4776 u72 72) u103 103),(R (R Z7715 u44 44) u108 108),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),Z5284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3048,(R (R Z5725 u96 96) u103 103),Z3048,Z3048⟩⟩,⟨⟨Z941,Z4216,(R Z7108 u24 24),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4856 u72 72) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z5395 u84 84) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3277 64),(R Z5836 u103 103),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z5984 u24 24),(R u1 Z18 1)⟩,⟨Z997,Z4252,(R (R Z7155 u44 44) u108 108),Z997⟩,⟨Z1761,(R (R Z4882 u72 72) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z5438,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3581,Z6414,(R Z165 u12 12)⟩,⟨Z1184,Z4486,(R (R Z7377 u44 44) u108 108),Z1184⟩,⟨Z1946,(R Z5130 u103 103),Z1946,Z1946⟩,⟨(R u56 Z2748 56),(R Z5535 u96 96),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3826,Z6723,(R u65 Z440 65)⟩,⟨Z1370,(R Z4642 u103 103),(R (R Z7614 u44 44) u108 108),Z1370⟩,⟨(R u109 Z2121 109),(R Z5224 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z5657 u96 96),Z2979,Z2979⟩⟩,⟨⟨(R Z695 u16 16),(R Z4046 u72 72),Z6984,(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z4802 u72 72) u96 96),(R (R Z7797 u44 44) u108 108),(R u93 Z1498 93)⟩,⟨Z2329,Z5312,Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R Z5753 u103 103),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3399,(R (R Z6076 u44 44) u108 108),Z35⟩,⟨(R u93 Z1077 93),(R Z4296 u84 84),(R Z7233 u24 24),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5058,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5459 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z3635,(R (R (R Z6468 u24 24) u44 44) u108 108),Z258⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z4527 u96 96),(R Z7506 u24 24),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z1967,(R Z5149 u103 103),Z1967,Z1967⟩,⟨Z2785,(R Z5565 u103 103),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z488 76),Z3878,Z6810,(R u76 Z488 76)⟩,⟨Z1408,Z4703,(R Z7654 u24 24),Z1408⟩,⟨(R Z2183 u108 108),(R Z5247 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2998,(R Z5681 u103 103),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4158 u103 103),Z7040,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),(R Z4825 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),(R Z5349 u84 84),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R Z5790 u103 103),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z6136,(R u65 Z69 65)⟩,⟨Z1127,Z4358,(R (R Z7313 u44 44) u108 108),Z1127⟩,⟨Z1845,(R Z5085 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z5482 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3682,(R (R Z6542 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1323,(R Z4550 u96 96),(R (R Z7549 u44 44) u108 108),Z1323⟩,⟨Z2001,Z5177,Z2001,Z2001⟩,⟨(R u56 Z2843 56),(R Z5601 u96 96),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z531,(R (R Z3988 u72 72) u84 84),Z6857,Z531⟩,⟨(R Z1437 u12 12),(R (R Z4760 u72 72) u103 103),(R Z7683 u24 24),(R Z1437 u12 12)⟩,⟨Z2233,(R Z5266 u96 96),Z2233,Z2233⟩,⟨Z3033,(R Z5711 u96 96),Z3033,Z3033⟩⟩,⟨⟨Z906,(R Z4192 u84 84),(R Z7083 u24 24),Z906⟩,⟨(R u93 Z1591 93),(R Z4842 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R (R Z5371 u84 84) u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3265 64),Z5816,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R (R Z6266 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1147,(R Z4439 u103 103),(R Z7337 u24 24),Z1147⟩,⟨Z1871,Z5105,Z1871,Z1871⟩,⟨(R Z2675 u120 120),Z5509,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3741,(R (R Z6636 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,Z4610,Z7588,Z1349⟩,⟨(R u56 Z2046 56),(R (R Z5200 u84 84) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2934 113),(R Z5626 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4018 u72 72) u103 103),(R (R Z6925 u44 44) u108 108),(R u76 Z593 76)⟩,⟨(R u29 Z1481 29),(R Z4781 u72 72),Z7743,(R u29 Z1481 29)⟩,⟨(R u45 Z2312 45),(R Z5289 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R (R Z5730 u96 96) u103 103),Z3052,Z3052⟩⟩,⟨⟨Z953,(R Z4222 u103 103),(R Z7112 u24 24),Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4860 u72 72) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5403 u84 84),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z5845,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6006,(R u65 Z22 65)⟩,⟨Z1004,(R Z4266 u84 84),Z7163,Z1004⟩,⟨Z1770,(R Z4888 u72 72),Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z5444,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3591,Z6426,(R u76 Z182 76)⟩,⟨Z1193,Z4510,(R (R Z7381 u44 44) u108 108),Z1193⟩,⟨Z1951,Z5136,Z1951,Z1951⟩,⟨Z2759,(R Z5540 u96 96),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z452 65),Z3835,Z6735,(R u65 Z452 65)⟩,⟨Z1382,(R Z4647 u103 103),(R Z7635 u24 24),Z1382⟩,⟨Z2145,Z5229,Z2145,Z2145⟩,⟨Z2986,(R Z5662 u96 96),Z2986,Z2986⟩⟩,⟨⟨Z714,Z4123,(R (R Z7002 u44 44) u108 108),Z714⟩,⟨(R u29 Z1502 29),(R Z4808 u72 72),(R (R Z7801 u44 44) u108 108),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R Z5322 u84 84),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5762 u103 103),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z6086,(R u1 Z39 1)⟩,⟨Z1091,(R Z4310 u84 84),(R (R Z7258 u44 44) u108 108),Z1091⟩,⟨Z1819,Z5066,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z5464,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3642,(R Z6480 u24 24),Z267⟩,⟨(R u93 Z1281 93),(R Z4532 u96 96),Z7517,(R u93 Z1281 93)⟩,⟨Z1972,Z5155,Z1972,Z1972⟩,⟨(R u56 Z2796 56),Z5576,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u76 Z498 76),Z3882,(R Z6818 u24 24),(R u76 Z498 76)⟩,⟨Z1412,Z4722,(R Z7661 u24 24),Z1412⟩,⟨Z2187,Z5252,Z2187,Z2187⟩,⟨Z3009,(R Z5686 u103 103),Z3009,Z3009⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4171,(R (R Z7046 u44 44) u108 108),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1553,(R Z4829 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R (R Z5355 u84 84) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,(R Z5795 u103 103),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z6156,(R u1 Z89 1)⟩,⟨Z1133,(R Z4379 u96 96),Z7322,Z1133⟩,⟨Z1851,Z5089,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z5487 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z3707,Z6552,Z302⟩,⟨Z1330,(R Z4559 u103 103),(R Z7568 u24 24),Z1330⟩,⟨(R u56 Z2033 56),Z5184,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z5606 u96 96),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z3995 u72 72),(R (R Z6865 u44 44) u108 108),(R u76 Z541 76)⟩,⟨(R u76 Z1449 76),(R Z4766 u72 72),(R (R Z7698 u44 44) u108 108),(R u76 Z1449 76)⟩,⟨(R Z2238 u108 108),Z5270,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3038,(R Z5716 u96 96),Z3038,Z3038⟩⟩,⟨⟨Z927,Z4202,Z7097,Z927⟩,⟨(R u93 Z1595 93),(R Z4847 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R Z5380 u84 84),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z5822 u103 103),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,(R Z6356 u24 24),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),Z4451,Z7353,(R Z1169 u24 24)⟩,⟨(R u45 Z1886 45),Z5112,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2679 u84 84) u120 120),Z5516,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3761,(R (R Z6644 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1353,Z4615,Z7593,Z1353⟩,⟨Z2067,(R Z5205 u84 84),Z2067,Z2067⟩,⟨Z2953,(R Z5631 u103 103),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4023 u72 72),Z6954,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1486 93),(R (R Z4785 u72 72) u84 84),(R (R Z7751 u44 44) u108 108),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5293,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3059 64),(R Z5736 u96 96),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z962,Z4230,Z7120,Z962⟩,⟨Z1735,(R Z4866 u72 72),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z5415 u84 84),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z5860,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z6034,(R u65 Z26 65)⟩,⟨Z1042,(R Z4278 u84 84),(R Z7203 u24 24),Z1042⟩,⟨Z1789,(R Z4893 u72 72),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z5451,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R Z6449 u24 24),(R u65 Z221 65)⟩,⟨Z1197,(R Z4516 u96 96),Z7491,Z1197⟩,⟨Z1957,(R (R Z5140 u96 96) u103 103),Z1957,Z1957⟩,⟨Z2777,Z5549,Z2777,Z2777⟩⟩,⟨⟨Z466,Z3857,Z6793,Z466⟩,⟨Z1390,Z4666,(R Z7639 u24 24),Z1390⟩,⟨(R Z2159 u44 44),Z5234,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,Z5669,Z2990,Z2990⟩⟩,⟨⟨(R Z746 u16 16),Z4138,(R (R Z7016 u44 44) u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4814 u72 72),(R (R Z7821 u44 44) u108 108),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R Z5331 u84 84),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5767 u103 103),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6114,(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R Z4326 u96 96),(R (R Z7274 u44 44) u108 108),(R Z1116 u24 24)⟩,⟨Z1825,Z5072,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z5470,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3651,(R (R Z6508 u44 44) u108 108),Z283⟩,⟨(R u93 Z1293 93),(R Z4536 u96 96),Z7526,(R u93 Z1293 93)⟩,⟨Z1976,Z5160,Z1976,Z1976⟩,⟨Z2831,Z5585,Z2831,Z2831⟩⟩,⟨⟨Z504,Z3888,Z6831,Z504⟩,⟨Z1417,Z4732,(R (R (R Z7667 u24 24) u44 44) u108 108),Z1417⟩,⟨(R Z2210 u44 44),Z5257,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3023,Z5699,Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4180,Z7058,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R Z4833 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),(R Z5362 u84 84),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3254,Z5804,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z6191,(R u1 Z99 1)⟩,⟨Z1137,Z4410,Z7326,Z1137⟩,⟨Z1860,Z5096,Z1860,Z1860⟩,⟨(R u56 Z2635 56),Z5496,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z309,Z3716,Z6580,Z309⟩,⟨Z1337,Z4584,(R Z7572 u24 24),Z1337⟩,⟨Z2037,Z5191,Z2037,Z2037⟩,⟨(R u56 (R Z2863 u24 24) 56),Z5612,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4003 u72 72),Z6870,(R u76 Z545 76)⟩,⟨(R u29 Z1470 29),(R Z4772 u72 72),Z7709,(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z5278,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R Z5720 u96 96),Z3044,Z3044⟩⟩,⟨⟨(R Z932 u84 84),(R Z4210 u96 96),Z7101,(R Z932 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z4851 u72 72) u96 96) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2470 80),(R Z5388 u84 84),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z5829 u103 103),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R (R Z6374 u44 44) u108 108),Z139⟩,⟨Z1175,(R Z4469 u96 96),(R (R Z7363 u44 44) u108 108),Z1175⟩,⟨(R Z1920 u103 103),Z5117,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z5524 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3773,Z6664,Z366⟩,⟨Z1357,(R Z4622 u103 103),Z7600,Z1357⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5211 u96 96),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z5644,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4030 u72 72),(R Z6973 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z4790 u72 72) u84 84),(R (R Z7769 u44 44) u108 108),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5300,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3070 64),(R Z5741 u96 96),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4236,Z7137,(R Z983 u84 84)⟩,⟨Z1750,(R Z4871 u72 72),Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z5420 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,Z5867,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37957 ok37957)
