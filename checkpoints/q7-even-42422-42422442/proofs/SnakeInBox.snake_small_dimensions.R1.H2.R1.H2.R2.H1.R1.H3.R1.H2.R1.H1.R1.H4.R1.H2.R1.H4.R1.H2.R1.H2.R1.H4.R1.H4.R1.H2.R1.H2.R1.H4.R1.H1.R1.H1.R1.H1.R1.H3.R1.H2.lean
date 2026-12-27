import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s42864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 14362001475) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 131955623329876) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 9395896332) (lf 8523604055) (lf 8523604055))) (node (node (lf 13355901063) (lf 3326231) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 1144014371850010678) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 8855337967672552390696) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 7969822184643240591382) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204103) (lf 3293515) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325524299813) (lf 7527028265980833103888) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071978770662473870) (lf 963870383869182006) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 108863999754296) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 3539321) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 95669054717996) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610110881991) (lf 78074452492296) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 891820483728162884) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204359) (lf 17249067249) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 756694358199435294) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747322053) (lf 8855193846986918133790) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 81373390077966) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111941) (lf 3309863) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856059428) (lf 954875282128011340) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 8264961094718503436332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 11006509092) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 3490135) (lf 96217938911371) (lf 96217938911371)) (node (lf 828761849185206420) (lf 864770301345923088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 101553901350691461164236816) (lf 8855446067257749012544) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856897071) (lf 127556637229126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782210711) (lf 878288798419763216) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007677) (lf 112161863598126) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 108860778528776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 140750776565830) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1008913529518686238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 7896107270340352737310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 118756785979406) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3424565) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 1008923970718318627) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 9371810776238875213870) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 1153029267752779812) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1225023080250851336) (lf 3490145) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 1008885489422041104) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610133) (lf 8855401037858544992332) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 17181638744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777399822) (lf 13087522846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 12691900407449987498056) (lf 8560172030501967134728) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310323383) (lf 1153056759033544792) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 954857684640227372) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 9372026940224896368670) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 134150351650836) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 3522881) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 100065222246416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713499443340) (lf 8265042163909842763828) (lf 112713499443340) (lf 112713499443340)) (node (lf 15906726091) (lf 127554489745446) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3244399) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 131951999451166) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070630109380) (lf 1144037459111116896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107241) (lf 891813886658396216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1843345) (lf 13087719478) (lf 1843345) (lf 1843345)) (node (lf 12819226783) (lf 139650862661696) (lf 12819226783) (lf 12819226783)) (node (lf 778315) (lf 1153056753664835592) (lf 778315) (lf 778315)) (lf 66528305946681)))) (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 131955757547606) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 134149814779916) (lf 1843423) (lf 1843423))) (node (node (lf 40134926016521) (lf 3473695) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 1144021520621748288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 7896125290236420390952) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1153056754604359702) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 3539277) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 9371720687753653223440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 9371954895824997842998) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 129754720993336) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107974313) (lf 109962706092076) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 90169080578056) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159701) (lf 972885277557784644) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1335435) (lf 141304358904001) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 878297595452440606) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 7527046288075924013086) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401323098192) (lf 90169483231246) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7379454313395251101828) (lf 3244331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532865973856010252) (lf 1008918479804039244) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 963864886311043116) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3277145) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296204436) (lf 8855337954478412857360) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102158438002440724053245970) (lf 8855355999663247949896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13503521126143666995246) (lf 14496235600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851410) (lf 810727102260609040) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1007679) (lf 131953073193006) (lf 1007679) (lf 1007679)) (node (lf 48934106603593) (lf 129751499767816) (lf 48934106603593) (lf 48934106603593)) (node (lf 69827109511271) (lf 1153056757825585222) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1144021518340046878) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 7896125284738862252062) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 17181032462) (lf 1990887) (lf 1990887))) (node (node (lf 42332338626571) (lf 3506487) (lf 42332338626571) (lf 42332338626571)) (node (lf 11142328850567594819598) (lf 1144031964036055126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 8265060175009817395246) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 8560262117887677497380) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956873) (lf 3228003) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957911) (lf 1143993478646005776) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 1008918474770874444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 17181769832) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966579351) (lf 11543085091) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 117659958689846) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509769) (lf 891787498379329544) (lf 123709622509769) (lf 123709622509769)) (lf 1144050111280365750))) (node (node (node (lf 4764852231) (lf 3375377) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160359) (lf 107213927415852) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 6715398561528040243240) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 6125057705276382412822) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 3227973) (lf 112709673787525) (lf 112709673787525)) (node (lf 7717953587) (lf 116557896908816) (lf 7717953587) (lf 7717953587)) (node (lf 16040681671) (lf 8265105214304626065460) (lf 16040681671) (lf 16040681671)) (node (lf 15772246187) (lf 17181229094) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801122309) (lf 3408241) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 95668786282536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070629994644) (lf 9395462156) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153054011731837160) (lf 1044936275599687736) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 6051207673089068548108) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543863466033208)))) (node (node (node (node (lf 548883) (lf 141304358953183) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 16107724912) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 15033368672) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1153022669072302092) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205152082650513412) (lf 3195173) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452171) (lf 954873085252239432) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 963862687287787560) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 7969741127546529169444) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879765196806) (lf 3260753) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702591025331) (lf 9371729694952907980816) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 17181376568) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238822162438) (lf 3473791) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565532897460) (lf 123156845821996) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 1153011673687425032) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724918087123332661300) (lf 8560262135479863541828) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 864780749256523806) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 7895990176750040891422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140752589668568) (lf 7969732108252646506510) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1006739467) (lf 3440941) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 112163273244748) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 9371954890327439704108) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 7969822192339821985828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 8855355968876922372112) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 16375513168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221203) (lf 918813493921603600) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 105565196386356) (lf 1564843) (lf 1564843)) (node (lf 66526426882121) (lf 7231952413996934955016) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975031351) (lf 140751984590928) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 954855490918711336) (lf 57728185999399) (lf 57728185999399)) (node (lf 127007083520135) (lf 8265105202209998159902) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925315) (lf 82473304375316) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3506491) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 123158389522528) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 8855446057362144362542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 1153049058962374692) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 98966650126366) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 9372026969911710318676) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946281) (lf 17181818990) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 999903581552427150) (lf 11678277678) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 123159866687688) (lf 972852292208951304) (lf 123159866687688) (lf 123159866687688)) (lf 66528440393833))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 900827139535339566) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8264952085320225423400) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988677) (lf 3162439) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 9664659472) (lf 12282388627) (lf 12282388627)) (node (lf 14966907023) (lf 9371954894725486215220) (lf 14966907023) (lf 14966907023)) (node (lf 62129722662989) (lf 1153022670817132582) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1243039680132456452) (lf 3539313) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 16509747227) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663525096) (lf 9002983986652628320312) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 116561923440716) (lf 175926223028284) (lf 175926223028284)) (node (lf 14899888330) (lf 7231862344203410636812) (lf 14899888330) (lf 14899888330)) (lf 1007731)))) (node (node (node (node (lf 1204357) (lf 1153061708850118846) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 17046683683) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 17046683768) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 9002983962463372509196) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3162407) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 109959216431171) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3391829) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 7527091316375616405520) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 8265096213702441074752) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 10939924496) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 98967723868206) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 8560036922513145774088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 9076843027138708570180) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 918841536971112478) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 7896026205547059920926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 9076536752677232869390) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 3359023) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1008922871206674499) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 8264961095818015064110) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820872) (lf 7969876235535350530084) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 44531361882121) (lf 3375457) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258007) (lf 8855391997673941401616) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 17114734831) (lf 129756868477016) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 107212048367632) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 1153022668803866632) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310421719) (lf 9003056061838852423768) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 878297596391964716) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 8855446048566051340318) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940491) (lf 3408193) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260774) (lf 92368640737296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 101166210285606) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 112160789856286) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 9372026971011221946454) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171752) (lf 882806687403638840) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12953313425) (lf 12080930868) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 8560262102494514708488) (lf 761931) (lf 761931)) (lf 66528440295481))) (node (node (node (lf 10134610055) (lf 3162391) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 1080962874132160564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 7379562412976084877352) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 711647914015047696) (lf 1482805) (lf 1482805)) (node (lf 122059348295822) (lf 8855337975369133785142) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057873101) (lf 8560262118987189125158) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12147925125) (lf 3342711) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151126) (lf 972885277557686299) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1153049060304551992) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078370853) (lf 14228414548) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744825) (lf 13691191372) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 8781388846397831544844) (lf 1826911) (lf 1826911)) (lf 17181868268))))) (node (node (node (node (node (lf 90117) (lf 69826975227999) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 14362894422) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 14228062292) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 118756651761676) (lf 6376054815) (lf 6376054815))) (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 918841539252813888) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 900812292504485928) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9076626829067826954262) (lf 7449944167) (lf 7449944167))) (node (node (lf 25839664226311) (lf 3375437) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987297813) (lf 8855193839290336739344) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9371909859828724056118) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177957) (lf 12348686392) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 98967589650476) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653084887) (lf 6789041405042750504968) (lf 135804653084887) (lf 135804653084887)) (node (lf 16309182643) (lf 7969885260326791331908) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335431) (lf 17249067233) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 774708756708950046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 9371702681051725103134) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 6051207674188580175886) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 3326247) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532857727317475340) (lf 954875276826345539) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262138234951729288) (lf 7527172396562072010796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 118758262374436) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 3539287) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296319140) (lf 7527172381168909221904) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728595) (lf 1008911877701107776) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 134153707094086) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145159) (lf 756694357259911184) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 116559910174766) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 9127460872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560262136579375169606) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1080950779504255006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 8265042151815214858270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 127552879132686) (lf 1876163) (lf 1876163))) (node (node (lf 909820592747806859) (lf 3359031) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142112669538808283150) (lf 1008923970718318659) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 7527172397661583638574) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 7969885242734605287460) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1225023080250834952) (lf 3514795) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 9371954874934276915216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 963882478497087564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943791) (lf 129757942218856) (lf 16040943791) (lf 16040943791))) (node (node (lf 86441664369572064459407374) (lf 11275624488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 109963377180726) (lf 4362592287) (lf 4362592287)) (node (lf 12691900407449987481672) (lf 9002893888271801679880) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204310192311) (lf 9076897090125446414440) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 1008913530458210348) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 7895981175048344272936) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 135249863294996) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3547567) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 105562780467216) (lf 1466419) (lf 1466419)) (node (lf 129756131049612) (lf 900818889574252596) (lf 129756131049612) (lf 129756131049612)) (node (lf 15906726059) (lf 130853024677926) (lf 15906726059) (lf 15906726059))) (node (node (lf 945853788350218387) (lf 3285391) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968320663) (lf 10604183582) (lf 135801968320663) (lf 135801968320663)) (node (lf 972894631594852500) (lf 882780302010253320) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363565) (lf 7969885253729721565240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1843393) (lf 12885426211) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 112163608428616) (lf 17114325167) (lf 17114325167)) (node (lf 1007711) (lf 6051171644292049518604) (lf 1007711) (lf 1007711)) (lf 66527500640313)))) (node (node (node (node (lf 155655) (lf 14093884496544365527102) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 14362280022) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 135249326424076) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740061023700435124228) (lf 3490079) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 8265060171711282511912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 91270471270436) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961376916589078724614) (lf 3178833) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593222676) (lf 6715398548333900709904) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395921) (lf 7527172407557188288576) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177901) (lf 130854232637496) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 112161729380396) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 6789140484234552836104) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306159669) (lf 1044942872669454404) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1597579) (lf 17248952545) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 810734798842003486) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 8264916051025648255006) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321433) (lf 6789140487533087719438) (lf 15101321433) (lf 15101321433))) (node (node (lf 900812293645844612) (lf 3326251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 95119232770189) (lf 1080976068271767619) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 9371909854331165917228) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 134151425392676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 3293529) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 900799098364952592) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 918844283200045128) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182190) (lf 15570108496) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 963870385950048390) (lf 878301992559493136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 11677925422) (lf 417835) (lf 417835)) (node (lf 66526426882133) (lf 130851011411976) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 1044953867785797712) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 819747502097350696) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 8265060166213724373022) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 828740402130911246) (lf 1892547) (lf 1892547))) (node (node (lf 42334217674763) (lf 3522871) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218744414351) (lf 1144031966183538774) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 8265105211006091182126) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 9076770951952484466724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731940489) (lf 3309923) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 92369580261406) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 9371954907919625748556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718383) (lf 130857722298476) (lf 17114718383) (lf 17114718383))) (node (node (lf 12819095695) (lf 11544059948) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 123709622493385) (lf 7969885227341442498568) (lf 123709622493385) (lf 123709622493385)) (lf 1144050111280234678))) (node (node (node (lf 2617434119) (lf 3408145) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 1144008874291871788) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453641) (lf 8264925063722461151272) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 90170020102166) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021453) (lf 3260741) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 9371909858729212428340) (lf 13624729743) (lf 13624729743)) (node (lf 1071986469458493610) (lf 828753596270444582) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1243022085866012676) (lf 3441009) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076626847213796245654) (lf 98967321215016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 12348489755) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 1107986671322398776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 319523) (lf 13422362659) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 131954818023496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827027) (lf 6125057699778824273932) (lf 1827027) (lf 1827027)) (lf 13872496543862660726840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1335416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 7969876222341210996748) (lf 2089183) (lf 2089183))) (node (node (lf 9740205152083120300038) (lf 3260709) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9371909852132142661672) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 8560036937906308562980) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3293521) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 6715425569931664982032) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 8855355995265201438784) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 108864805060676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 3506559) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717040857256) (lf 131952938975276) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804653068487) (lf 91268592222216) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662549) (lf 8707836088069808390212) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 1089541) (lf 1089541)) (node (lf 127004935774343) (lf 878307491057238046) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 8264925058224903012382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 8560027918612425900046) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3457325) (lf 5033287691) (lf 5033287691)) (node (lf 95119165653132) (lf 1144026468625399884) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 8560118002699601379364) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3440987) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 918813496874467344) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 16509747280) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221195) (lf 918841536031588368) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 112162266251316) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 828737103596027912) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213253971786519461942) (lf 1108013059601662032) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 92369916461096) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 8855401012569777553438) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674757) (lf 3522875) (lf 42334217674757) (lf 42334217674757)) (node (lf 131404458746023) (lf 1144037463741677664) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1008901982096457774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461640) (lf 9003074047650059616292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3422740499) (lf 3228009) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 8855446079352376918102) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946257) (lf 135256305746036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302673) (lf 11677491246) (lf 1302673) (lf 1302673)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 123159866671304) (lf 1044909887320621064) (lf 123159866671304) (lf 123159866671304)) (lf 66528440393817))) (node (node (node (lf 10134560903) (lf 3195157) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 918841538044854318) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852101) (lf 7379517376979811090472) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 101165136543766) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472325) (lf 3211591) (lf 13758472325) (lf 13758472325)) (node (lf 16308953267) (lf 139647641436176) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 8265006136212335362102) (lf 16040648847) (lf 16040648847)) (node (lf 62129722662957) (lf 882796791798988838) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12147925139) (lf 3309941) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 112161460944936) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 2097179) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 9076770962947600744504) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 117661435084876) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749)) (lf 1007723)))) (node (node (node (node (lf 1335429) (lf 1153061708849987774) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 17046986878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 6420223629252828135454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 1153040261258608652) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 110512261111943) (lf 3211559) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 109964249989192) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 9371729710346070769708) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3490133) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 8264961079325340647440) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716465226405969936) (lf 954868682172563520) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574827) (lf 17181474884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782145171) (lf 9664225296) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 100067235512366) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 1153012773199069192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 1153049061109858372) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 954849988058832926) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 91268994875406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3457327) (lf 13624254603) (lf 13624254603)) (node (lf 129753983254668) (lf 1080980466318344259) (lf 129753983254668) (lf 129753983254668)) (node (lf 1679437) (lf 819750797746552878) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 8560172045895129923620) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 954842293893496848) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 954875279242330188) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 130856380121176) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551816850382935736334) (lf 1144021517400522768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 103972048137830297584173128) (lf 7305793433487435923464) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140204310421687) (lf 9076843038133824847960) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3457291) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 810742501865848876) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 1008893186003435550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 101165002326036) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3440961) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 94567664025616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 7896026217641687826484) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992018976014504) (lf 107763280150566) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 1144031961552978006) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171728) (lf 7969876246530466807864) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15100797073) (lf 12080144436) (lf 15100797073) (lf 15100797073)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 1007709) (lf 1153040260990173192) (lf 1007709) (lf 1007709)) (lf 66528440164409))) (node (node (node (lf 11208351879) (lf 3211543) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 900819985864613942) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 8265006128515753967656) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 134150485868566) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3342663) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 9371657637358869921808) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 900819989085880374) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057873069) (lf 1153040263003439142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408773) (lf 3424633) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 131952670539816) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748167) (lf 972885279906660420) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1153052358839484472) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078338053) (lf 14227767363) (lf 29140078338053) (lf 29140078338053)) (node (lf 17248559295) (lf 139651667968076) (lf 17248559295) (lf 17248559295)) (node (lf 6510338135) (lf 9076536751577721241612) (lf 6510338135) (lf 6510338135)) (lf 2097396))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529118) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 15033172003) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 139652204838996) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 127552744914956) (lf 8523603999) (lf 8523603999))) (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 1008911880586788928) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 9371846801737359360040) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1153022669743390742) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3391821) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 9371702673355143708688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 8855446061760190873654) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 118759604551736) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023593) (lf 100067101294636) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610110881943) (lf 82472499068936) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019665060905138) (lf 8560181070686570725444) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597575) (lf 17249067201) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 878296495940796446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 6420241643651337650206) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 82472901722126) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 756683911430455428) (lf 3424553) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532865973856059404) (lf 954875284275494988) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296258696) (lf 7822338316140471222316) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3178841) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 7822320286348798918672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5839167571) (lf 9371954901322555981888) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 135253218738246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 819742003734659206) (lf 878296495001272336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 117659421818926) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 118756383326216) (lf 1777753) (lf 1777753)) (node (lf 69827109511283) (lf 1153040265150922822) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 89620801847326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 8855337962174994251806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 129751902421006) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3408183) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1008923977362178134) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 7822338317239982850094) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 8560181053094384680996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 1080943083460100112) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632900) (lf 9371909871923351961676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 130857453863016) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546511) (lf 11274838056) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 112162400469046) (lf 8523358271) (lf 8523358271)) (node (lf 123709622509781) (lf 9076680864566774104072) (lf 123709622509781) (lf 123709622509781)) (lf 135805189939383))) (node (node (node (lf 1543626759) (lf 3211535) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 1080971124496269356) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 8264916056523206393896) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 17181081620) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940485) (lf 3178821) (lf 9731940485) (lf 9731940485)) (node (lf 3691421747) (lf 109960827043856) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 7896125296833490157620) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 134151559610406) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070630109332) (lf 738667307118845964) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419363561) (lf 1153030368606601272) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 123158188507280) (lf 12886237248) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114325151) (lf 116561655005256) (lf 17114325151) (lf 17114325151)) (node (lf 778267) (lf 78074720927756) (lf 778267) (lf 778267)) (lf 13872496543863466164312)))) (node (node (node (node (lf 548871) (lf 115457101795695841518534718) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 16107462768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 139652339056726) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 17181016076) (lf 1827031) (lf 1827031))) (node (node (lf 9740205138888510980100) (lf 3522847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 954873083104755784) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 8855355982071061905448) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 6789149506826970382372) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 3211601) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 7379481334988652527632) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418129) (lf 8265042170506912530496) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 134152767569976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777031044682629126) (lf 3408255) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288703145) (lf 116559775957036) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164807) (lf 7969732104954111623176) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 1107993268392165444) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335443) (lf 17248952513) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 819744752982736926) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 9371720695450234617886) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821471) (lf 7231862345302922264590) (lf 17248821471) (lf 17248821471))) (node (node (lf 900812294115631238) (lf 3375405) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739125925) (lf 1080976073842098252) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328511995280900106) (lf 8855446056262632734764) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3342681) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796967) (lf 9371846788543219826704) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 9371864833728054919240) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 15838576720) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386419851398) (lf 900799095143686160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 139649654702126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 134149546344456) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 1062968266563715152) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 864783498371137576) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 918821193455861790) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1153022669206519822) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582149) (lf 3359035) (lf 24740152582149) (lf 24740152582149)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 963865985822670894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 1153040262869221412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724123619464) (lf 3342691) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091751) (lf 94568603549726) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 1080976068808933452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017710) (lf 135255768875116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14966579343) (lf 11543273516) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 131953610063926) (lf 4228243487) (lf 4228243487)) (node (lf 123159866687700) (lf 8560181037701221892104) (lf 123159866687700) (lf 123159866687700)) (lf 1112522164304265398))) (node (node (node (lf 4764917767) (lf 3457297) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 1144021519279570988) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 9371729708147047514152) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 7231862349700968775702) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758505101) (lf 3293509) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 8855446060660679245876) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 7969822193439333613606) (lf 1941613) (lf 1941613))) (node (node (lf 1243039680132456466) (lf 3457393) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 12349038648) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541484) (lf 140749837041720) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 13422755912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (lf 13872496542763149099064)))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 983107) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 16107110512) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 972854491232206860) (lf 1826975) (lf 1826975))) (node (node (lf 9740205152083120300036) (lf 3309861) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15771984011) (lf 1080973874818842696) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 8855446054063609479208) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 9002758795676143108132) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 3342675) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 810727105817378832) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 918839885153534016) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 13153992772) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 3539327) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565532897448) (lf 11543707692) (lf 105565532897448) (lf 105565532897448)) (node (lf 122609976533143) (lf 6789149491433807593480) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662517) (lf 9076770969544670511172) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 900827138461597726) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 8855220868584682405918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 8781388847497343172622) (lf 942181) (lf 942181))) (node (node (lf 80396297311661228071944203) (lf 3506477) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 129753983303844) (lf 963886879429279828) (lf 129753983303844) (lf 129753983303844)) (node (lf 1925323) (lf 8264952088618760306734) (lf 1925323) (lf 1925323)) (node (lf 66528037642281) (lf 1153022670682914852) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 3539291) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 9371864802941729341456) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 1008916275747618888) (lf 16309182611) (lf 16309182611)) (node (lf 16175194343) (lf 2097232) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220749) (lf 954842291477438480) (lf 1220749) (lf 1220749)) (node (lf 12752142506) (lf 116560312827956) (lf 12752142506) (lf 12752142506)) (node (lf 66526963769429) (lf 7969822176946659196936) (lf 66526963769429) (lf 66526963769429)) (node (lf 113038991888536552793096246) (lf 140753058463824) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221666949) (lf 3260681) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 1144006675268616232) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430036103) (lf 963857189729648670) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 8707601874500905631764) (lf 1990851) (lf 1990851))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 1144046259834699888) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 9371954891426951331886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461608) (lf 9076897052742051069988) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570224147) (lf 3260777) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 105563719991326) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 9371954913417183887446) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913489) (lf 17181868148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1581215) (lf 13087653934) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 112163071557696) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 1107960283043332104) (lf 778333) (lf 778333)) (lf 66528440393785))) (node (node (node (lf 11208302727) (lf 3277077) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 1144009973803499566) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 7896026211044618059816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 108861718052886) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 6420178585559972954128) (lf 16308920467) (lf 16308920467)) (node (lf 16040845455) (lf 7527172402059630149686) (lf 16040845455) (lf 16040845455)) (node (lf 62129722466349) (lf 1044926379995037734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408787) (lf 3252619) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 116559507521576) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 891820483057057819) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896979) (lf 9003056044246666379320) (lf 7986896979) (lf 7986896979))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 123158993305676) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321741) (lf 7969732107153134878732) (lf 6510321741) (lf 6510321741)) (lf 17248985325)))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7379454321087469649950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 1153056753933271052) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 92918464454789) (lf 3227943) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 1144024264971190339) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 8264952087519248678956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3359063) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 8855256889685120040976) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755344) (lf 8265105220901695832128) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929839) (lf 13288210502) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985488007) (lf 13087408144) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 105564793733166) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 101164197019656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443416757) (lf 972886377069412422) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 963877533244899358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504451858498) (lf 8855256897381701435422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 101164599672846) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3506479) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 116559172272212) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 9371765740242601426990) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807456308923179341512744) (lf 9002893903664964468772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035389073414974177288) (lf 3440993) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 9371900831738748370960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 9371900864724097204300) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 134154915053656) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 12080578612) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438565960) (lf 882780299124572168) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805995245751) (lf 1153049062452035672) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 878301994438541356) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1646665) (lf 9371954882630858309662) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 9932767252) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3473729) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 95667175669776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 11140726822) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 117658348077086) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 1080987063925211232) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662138960) (lf 8560172056890246201400) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15101075615) (lf 12215148598) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 131954281152576) (lf 12819292319) (lf 12819292319)) (node (lf 761883) (lf 9076842994153359736840) (lf 761883) (lf 761883)) (lf 66528306077785))) (node (node (node (lf 13355835527) (lf 3277079) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 918841538581725238) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 135249997512726) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3424585) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 6420223621556246741008) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783528078) (lf 8265060179407863906358) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906726093) (lf 1153049059096592422) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295670933) (lf 3449251) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136297) (lf 11275272232) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415315) (lf 118753162035227) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662515) (lf 9076897063737167347768) (lf 16443662515) (lf 16443662515))) (node (node (lf 55528894341157) (lf 14362001443) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559289) (lf 117661971955796) (lf 17248559289) (lf 17248559289)) (node (lf 8523620447) (lf 91268860657676) (lf 8523620447) (lf 8523620447)) (lf 2097388))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529086) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 15033720928) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 130851279847436) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 3440927) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 1008913531800387648) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485877828) (lf 7822338313941447966760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 1153040261929697302) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 3490125) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 774698308798349328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 1008906380142968886) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 127555697705016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 6125057697579801018376) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 1153030369411907652) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 141304358904033) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 783713201077731358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 7379472335485979164702) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 6125057700878335901710) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900799099506311300) (lf 3457321) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 1008918473160097859) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296242312) (lf 7896161321232462676012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3211609) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098977826827436180) (lf 8265042144118633463824) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5704933395) (lf 7822338331533634011208) (lf 5704933395) (lf 5704933395)) (node (lf 69826438291503) (lf 17181491270) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963857191810515078) (lf 878297594512916496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516123) (lf 123156980039726) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 127552476479496) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440377399) (lf 1153049061244076102) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 107212987891742) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 7822338308443889827870) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 135249460641806) (lf 1925351) (lf 1925351))) (node (node (lf 24740152582155) (lf 3424567) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567594852366) (lf 117658683899990) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140365) (lf 7896125293534955274286) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 1153030367264423972) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3195235) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 9372026932528314974224) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 8855446073854818779212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 135255500439656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819095703) (lf 13087604776) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 1153029265873731592) (lf 119311441764553) (lf 119311441764553)) (lf 1144050111280365782))) (node (node (node (lf 2617368583) (lf 3244303) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 94566053601324) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852103) (lf 774711502937882664) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 140747421122580) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 3195205) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187603) (lf 112159850332176) (lf 3557187603) (lf 3557187603)) (node (lf 129756131000460) (lf 8265060178308352278580) (lf 129756131000460) (lf 129756131000460)) (node (lf 16040943787) (lf 135251071254566) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 94569274638376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 738667312957390860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 972878680488017976) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 117661166649416) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1007691) (lf 6051198665889813790732) (lf 1007691) (lf 1007691)) (lf 13872496543863466164280)))) (node (node (node (node (lf 155659) (lf 141304358953199) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 828739302619283468) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 954873077803057219) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 8265096200508301541416) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 7231871364596804927524) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448981879765196810) (lf 3244369) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101716973740181) (lf 783705508053106704) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 7822338327135587500096) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676941) (lf 135252279214136) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044239291965458) (lf 3441023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 864792845495992488) (lf 117659287601196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 118211661586583) (lf 8560027915313891016712) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272185396) (lf 140750642348100) (lf 13724918087124272185396) (lf 13724918087124272185396)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 819741998096760862) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 7379481342685233922078) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 7305649321597894688782) (lf 17248821465) (lf 17248821465))) (node (node (lf 900812294115631236) (lf 3391789) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739125901) (lf 112158239719491) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679563) (lf 1008900882584829996) (lf 1679563) (lf 1679563)) (node (lf 66528037642343) (lf 17181212708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 7822338300747308433424) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 8855392028460266979400) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 15972810832) (lf 16175194347) (lf 16175194347))) (node (node (lf 253979) (lf 900827137522073616) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 100067638165556) (lf 1564851) (lf 1564851)) (node (lf 66526963769431) (lf 17180983304) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440148023) (lf 1108004263508508752) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 900827139132686376) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 9371864810638310735902) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1153040261392826382) (lf 1990891) (lf 1990891))) (node (node (lf 42332338626565) (lf 3391803) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971407) (lf 123156242038880) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 9371909855430677545006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 9076843009546522525732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 95668115193886) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 8855401042256591503444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 17181802604) (lf 1974385) (lf 1974385))) (node (node (lf 14966841503) (lf 13087637548) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 12214796342) (lf 8523341871) (lf 8523341871)) (node (lf 119311374647496) (lf 1153030365385375752) (lf 119311374647496) (lf 119311374647496)) (lf 1144050110474928310))) (node (node (node (lf 4765048839) (lf 3490065) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 819750800632234030) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 7896017203845363302440) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 7305649325995941199894) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 131951059927056) (lf 16308936883) (lf 16308936883)) (node (lf 16040845511) (lf 1008905280631341108) (lf 16040845511) (lf 16040845511)) (node (lf 62129722712141) (lf 8560118003799113007142) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 14496522328) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541480) (lf 8560262128882793775160) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 139651399532616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 6789140486433576091660) (lf 1728715) (lf 1728715)) (lf 1040507)))) (node (node (node (node (lf 1138821) (lf 1153061708850118878) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1597560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 139654083887216) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587295) (lf 8707836057283482812428) (lf 17114587295) (lf 17114587295))) (node (node (lf 92918464454791) (lf 3326245) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 109962102505544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 1008898683561574440) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 9076545771971115532324) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 3375445) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 7379517363785671557136) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078755400) (lf 7896161332227578953792) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 118760409858116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 1335363) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532881064) (lf 139649520484396) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1153040265016705092) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 918821190502998046) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 7896017198347805163550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 9002749776382260445198) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3522861) (lf 9597722763) (lf 9597722763)) (node (lf 129753983303820) (lf 963886881576763476) (lf 129753983303820) (lf 129753983303820)) (node (lf 1663115) (lf 7896026214343152943150) (lf 1663115) (lf 1663115)) (node (lf 66527500509225) (lf 7305793448880598712356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 3318163) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 7896161305839299887120) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929188018558074372242) (lf 1080973869785677896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 127557845188696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1212556) (lf 1080971122617221136) (lf 1212556) (lf 1212556)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925)) (node (lf 66526426865737) (lf 8560117987306438590472) (lf 66526426865737) (lf 66526426865737)) (node (lf 113039213253971785714155574) (lf 140753998102608) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 783720904101576748) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 9371909846634584522782) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 9076536755975767752724) (lf 1990819) (lf 1990819))) (node (node (lf 9887797105876965343236) (lf 3375425) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 855780147877691534) (lf 86871082516496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 9372026949020989390894) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 1153056755543883812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 109961766567966) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1080981566367072342) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 17181884534) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1843359) (lf 12080021539) (lf 1843359) (lf 1843359)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 140746615816200) (lf 761939) (lf 761939)) (lf 66528440295513))) (node (node (node (lf 13355786375) (lf 3293461) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 918833285130903604) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 8264961092519480180776) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 10066984982) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758734477) (lf 3260743) (lf 13758734477) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 8855148803294062952464) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528134) (lf 8265042165009354391606) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175177963) (lf 140748629082150) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283283) (lf 3277175) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136309) (lf 117659019165736) (lf 66524279136309) (lf 66524279136309)) (node (lf 103366625961301253300994070) (lf 107757508788251) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896947) (lf 9076843020541638803512) (lf 7986896947) (lf 7986896947))) (node (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 131955086458956) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 8560027917512914272268) (lf 6241820749) (lf 6241820749)) (lf 17181868268)))) (node (node (node (node (lf 1138823) (lf 1148553160883421374) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 17047249022) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8264898036627138740254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 6051198666989325418510) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 3260711) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068316684945203691532) (lf 1144024269602144328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 972888033719779464) (lf 7896026213243641315372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745239183) (lf 3424599) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 819734305072136208) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078722576) (lf 963875881427320896) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574823) (lf 118760544075846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118208171532423) (lf 711647910458277904) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 109962840309806) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 107761266884616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 1044943972181082182) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 1008895937332641822) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 9371810767442782191646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 9530114062) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3391797) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 116556286296131) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 8265006131814288850990) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 9076680879959936892964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1225023080250851340) (lf 3473761) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 963849493148254224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718443) (lf 135254426697816) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 139650057355316) (lf 4362592311) (lf 4362592311)) (node (lf 12691900403601495457864) (lf 7969876220142187741192) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310323415) (lf 9076897081329353392216) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 900827139401121836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453701) (lf 1080950780041494558) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 118757188632596) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3506497) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664227982) (lf 98965710602256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 129756131049668) (lf 7527172400960118521908) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040960235) (lf 118758396592166) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3211631) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 9372026976508780085344) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792527921232) (lf 1153029269094957112) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1581201) (lf 12214362166) (lf 1581201) (lf 1581201)) (node (lf 17114325175) (lf 12885884992) (lf 17114325175) (lf 17114325175)) (node (lf 778323) (lf 1153049057083326472) (lf 778323) (lf 778323)) (lf 66528306077753))) (node (node (node (lf 11208417415) (lf 3293463) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 7822320299542938452008) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 17181098006) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226315) (lf 3457353) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864357) (lf 7379454313390888255504) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 8265105215404137693238) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726061) (lf 107764488110136) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 3506553) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 139649252048936) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441748119) (lf 76974940848136) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 1153056756886061112) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 14362632278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 123159530176596) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338079) (lf 101164465455116) (lf 6510338079) (lf 6510338079)) (lf 1999084))))))
set_option maxRecDepth 524288 in
private def p42864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a442b68442a27b18bc2e8513ba02a23ca89cc937114123c647888e4a26f1a7c40790c7226b193c3a651338cba1afa898c5850afe17c2897c6bf088244b6849894ea257071c1da51298802199c29e841ea13f235447d8440887f100c21f45a18816123484f459f8b3e17ac2d051278a561672892c7790cf61962891c53f083d44862e984470b99447e33d855921413f7e2048fdea23b00ec048511b867644220c6c4030886063443e88f6a2331a442b9844290af24dc42b511780e602aa1b6c6a500ee116a1b5c36b075e0db288ac045028a1f3a889c66f0dad44260f59108a2232274433c97510cd443e2c4845aa21b006400a81a4a21700540d351098d1201ac11251078322227c43ec96310f94416104817f0651440e0d787ef0bfa0f444048fcd037d440630684470b31404e0419012a1ff184c39c8816a0330f8c80c41ad808a029400f80f8835306b401081a8a1fb0dfc87b50fb83de013c10950f9878617fc2ec50f7977a0e145d84e07895e13e2702ce051c021d5470348b392de22ca87ac4ff09ee02fc09748b791c622da879c6870d7d43c614082c6a1df19fc10d45578aae17c2876c19702ba0c9c1c8435186a20d2c1da424587ba0f8412250eb881219fc10d817302fa00c40708438a1d30f6c1b250e782ae069a872c63d21c718fc3a64fd9858e1fbc7ec50e191aa2562478c98311e2110286fc779218d43760ab8180a1b705f419250d9816e04ba3e7c0b701f11f2e3e586490f9d435e7968f2f0ea23caa86ac1f121a71a9c12250d187aa4072867cf311e561f7479450cd932a234e1d688e311a5432e4c788c792fa231a864c7af0f562f42863c69f101e1f22834c52d0f093d1e8348f46a18b07cc1468030a187203c3a650a980c642a2860c331044942fe01186589f7f1a54220c40308813df67be87df0fba3dca7becf7d0fc63efa85ec2eb07693dbe3ea87d31edd42ee0f886a30cb142e67ee884ea16f057c2bf8536a16b099c3518075048142ce0389086a16315448504891811e2244857c98510a142b67ee894e922724dc48950aba126242a854c4030882023c47890a79306213a4c4c9891316245a852c28b05ad428e3a5812f09f142862048497213f012c21b509d8cb21dfc2f8509b892a1b4a84cc6970da9425e009888f130620d284ac3ad11ae262c466497b87820fb2422c84512f51076200841c887b100c21e5093930623c20ffc1e903fd424603980a6a11f2bac570818b15ad4236200866108ea1072845c77b0be1422633084790d7d421e14580bd025d42163ce87faa107185c1f2881ca103142c09f45d98bb2188a83fc42109c141f630787c3103541ee3cc87930cb141e631285d987e213564a0894311bd133e26785d909a941de1ec881ca0eb15e48088886815f1fec3fe87790cea1962056c0af002a02b2839c073015941c602a84329073214441bc013107220da837c5910be141b6312880b20d73f2c49c505b8b2e416a7a3cf371e0e1f6c7a35069a0d23c143ec8f3ea0d31f8c3eb8f0ea0cf0f8c40f50658ce210c2831c1f106a609a4121506187be2062823d0470272017c73b48778aba173241fc83f10ed417e2c3845aa08f04e403190471e3941762aa85f0a0b70d8c81f5059817a0b2c09750578f6a18d435f5047827201848238edca07300340009038a0ab0bcc1da505385d60d9a828c1c520a204ba7d7c05503013dae7d78f671ed21f5c7b54faf9f5e3eac3ed8fb29f5f1f8c3ec8faea0a3009c0d350478272017471f81c50262016c8239017025e0d7c1ac80bd0769411e09c805d1c7e0b2c1689047209f0d641da50478272017402d9046a09b055c0d5504b881207bc02b8030a09314ac2f850479c7e071416582d1205a0ed2822c28b056521ce4c28872a08719fc02b843491db24dc4765041838a0694013812ea07f1de43e6503d8a7e2f9281dc1590769225e029831f0301210e4218896a073198435f9009083d24a64b18928a04708140184883a046220a81bc71905b92136441884d206b24e43125033848a1a8c353881ea0631a9c121502f83e20912816c15d034940ae0ab81a4a053075c5aa50278e96409609682dca047262c49c502182f605d4018501f825a407614582dca03712bc27050198c261d2c40e501783e21aa4122486192ea218243ac96310e940564c288e6a0271aa4121491d93162472457c987115d24864a18920a023211448f500f96ca40360ea8be0a017239c4c28926a013239c4c28950a00f1ad47a2500592da1d6a801c845118e0cfa800c28b05b11c4e34c86d28db70a2c389820705691b6636c863d0db53ffe34f87c892db26244c58966908f211c4b64ffd86de0ecc1704ffb83e607d41da4ff985160ada7fbc7150ffd3fd61df8fe29fe7211c436813e90df237c09f8849909221ba7f8c20305653fbe46c88bf930e22fa7f6c40d081e17c27f5c5ab0a4a15227f4c5250af13f9e1758fe585160ed27f1c2e5067d3f8633786d29fbf19ec21b4fdd930622627edc3f507e523864ca83ed1097212c4704fd99016264445dc96f117522e64c588b89faf055c0184fd58a5615927e9c1af07860fc40e08fd191ae3f3e4c588829f9b264c445c94311153f2e4c589889f930fc41fac9891316235a1f9c3f507320fca7e3c1af0bfe0f0c0df46298962137a313c6290baa189a7e2c4b509ed) (q (ReplayFast.packedGroup 6 0x6324bbc1ef21d5228e03788a2812b1a2404a49758d3e47624b7c68d214d258e03c904092b701e4828494b83e240ca4a4c46d23a5250e2049124928301bc88c493780de469249ac3e921f924c63e88f6e925f19c484d492b83c640a20ddc1af037507060d781c0840307a410044198802106220dc4010835246e1b98ff4838706bc0e141bf835e06fa0dec1af0379089e0f582268887100c221422383d6088a110c1eb0441201e3f78806901b1fbc40648098fde2022402c7ef10091116201844490171fbc40548e388f2448a465c8e311952236471888c90e3238c438491592862502483c943123523564a189069077235441d484191aa210242cc8d510b112b649b84ac907b24dc41e490f926e24aa47cc93711f121fe49b887e816b25bc05a48ff92de23fa453c96f114d21b64b7886c91fb25f447e48c192fa2302452c97d114922a64c388a890b7261c42d4905930e241236ec98b0db922ae4c588aa9187262c461490192c625da144c975051123464ba890e90bf261442f4835930620d236ec95b0db918ee4a5863a919f252431d45e9926a17a2455c92f0bd122a649885e88a53245429444ad920212b21d6c8d10759216e46783ac851322a4144483b91560a2205ac85b0169004e41d8012906b20d4009483d907a004a420c841002548660399190a28f01bc8a3436d88160db28b0c46f22c109160f88244a1df07bc87750b583e242d285bc40f216d3efe0378fbea0e3102483850658812419282cc07b20b10a5e0f98296848307c4120423f83e208fa10dc1ef043508660f78218842b07bc10a421783de085a11ec1f1047910ce20484328873102421c445b8816116a17bc1f505ed14de2078536842707bc1094435881210d2218c409086140c603f9030a383184c8e051bd8d4a46f2831c07f20c541f61ef907ca02f020c80b50438812410a451c4030d2a451c45188d511f63efc2d88444a42f01a40378e26a42b0ecc1d88366a42707c411e81a1025d4846295859890c7218c47251ef88f247ba907c267239148362cb920b8d4a47b61ab903e844b1a240f591ed04494826025848d0155481e058810ca40b1cf43b751238082448a88dc68523da446a901c4910816161c1b651718cee45c27f3c3db1fcd453603a82672299480646a88a2a3ff203c3e5514184a245028fec3e103c947ee25984e2a3f30d1c1da51f787fa07928fac4af09c5475634f91d4a3e71a7c40791d8a3e3012c24b9116a3df010484490092245025612887d9012a47b685686bea06307c41b19030a25b44b435e51eb8bde168a8f4c2bd0219479e0f883550d4e08fa8f2c61523c712bc27b514d83e245328f0c54523bf24ec48cc9871231448e20086612245404e2019012a3bb1a9c1aa903ea3b7422c2f8815f0a6d476689a87c6883f100420f51d789d217c28c5c1eb044945060f586892315429e0f590a7058245028eac80f0f8d434e099808ea0af01fc0f8836321a525e6343844092b31a240f58225114623544ac897920ad474e32f87dd21e547260f891c8a3a300dc04851cf824a00c2809c56f088524ce0f883552025247e2ba85e9123e25f449951cd863a472e1fe8396a3930d4c80951458c5e1732884d145123122664c18899221145563bc867b22a94536353914ca38f10842e651c5855e0ed2870c85921c21af28e1d0e110b147063a59066a2d71ecc04845938b2645aa4a6c8a30c7623544a6510f8102443a8dfc4f10be146f620580810b2e116a8ddc2730dad41b62fe906ca37316cc60144ff895e17c227dc4fb0bda13fa431c98310c525864ba8960a20f018c0a89106a36f12bc89891630be1441e19d8573220e451a8dac047015542be33890aea36707140d351b18292029a8d7c6131fd942be2ad90ae919b262c46683aca29f1a6c8a751ad8c1218c28d5c7790f8d220646a8880a35319b436f87610e2d469e3198440a34b0cbc8a351a3808e029a8d0c1f12025456e3da915b1145467e2ae85d2a33b011c0525199816246628bfc06f22fd10de2048436a333466489f519b88824666086919790ce23d28cac6990da9454e2f785ed0b31239e473898500de454a8c9c247232301140a580a4a31f01140a580a6a2af12648ab4879930621e28c6c3570355462e1978224a31317bc2cc5171881201448b85187863a15743d0518586ae0e528c1c397072a0f748c0c30f076945fe89f9139012945f625784fc812b07ac04a517b91ce14fc4c289270b8545e61958394a2ef1e043e4517582a20642887c69b0816123c887511988060cec88c9147227344e447c517380c602428b8c4dd086945be02f8090a2db13642f8514f8ce2453a8b5c58d0be145a60e281a8a2cf14cc8b2c60d0be1458e31585d0a0bf102c34c848f20bd1ca63468728a14f1a34220495da14e257284fd09f11454586031913ea2bf1df41da515d86b60d841da515b91aa25e24a3c985128e18ea121c1f10485456634d848b22af19c436b51558abe0c743d0515391e63efa8a8c005032143060f58061012b1a4c86040938126000404a514f89161b4a8a6c3550485450e200803b083d42be20491428f6f0a4c1da47b3a15e239a31bc7b70c6e1eca8a5c03b225145260f58693067608928a1c0552285451e0f586950449418e34e9062a28b261c49d8620a287125421b514191f244e4111513f8806) (ReplayFast.packedGroup 6 0x424c4a786bf2266197c7538eaf1c4f1fd47554e1f81360284123845d092212348ec8e231c4e38c471686890cc247bc70f8157209a0cac1c48225030214e481c51d9848e3a2c7518e9d0d12019c33091ef044a44b61958e6b209a394a892c4410eaa44b2814c3330ae22f22762c77923a938d6471853f11d6405449489510b86145431949eb95ce2106257907e807b38a471a803d00ea210413589ea90c70434431841a9cdf39bc7368de900d202c42628ec19d820432420c03d00ea38d442089eb8156012c02289ea8d873a9474e86c31bd927ae750901b17c63a742628dec9083210471a803d00ea262c7508e6b048e099c74f806517ce15bc4f5417782ee058a4f5cea51d363a8c343918f088237b44799093202a253c1b68e9d223e3aac32f87df0d7d0db601f9028807b38a471a884106da00f47628e68807b0db44208e35007a27ac05681311f7e23cc47d92011cd6052c6f98be70d2a07ac03484030ae6061c0c58227020e37b4756883723b200fc3388e9c86db0db401e49eb848e09c41b68e6b13d63b165f3856f1d4644f474c49eba3a63a6a1b6ce8f1d3d00f67148e3510820db489280ad029639ac05681311d3e3a2c5f3856f13d6100c0328ec51f7e37cc47988fb0316061c9008227020e37b47518837007a00fc2e78e530ab63a72892c36d1c6a21047358065048e3a9474f8e8b12de44447df89411d520cac8498ead129e1a7c81f8eab129244947515221865644421b6ce3510820db47358be7224a487e75185711d59487630a83dd03a1004e009810ca42f012c8edc671086944e639e84fa9c6b449471a4ec58d121a547624e359d4244e471a51d98d321b5a89cc077130e44e28e9c32f222146de1768162a27721cc43d50b18eca1b4a856c699235541461d98364a0670bc40b14ffda0a23a6a009c867002523c601f8687205244ec22146c3807e40a434388f08d83234447446338d8618cc3604f6f9bd215bc6fa4ec78cee47d275bc55f1fbd3a3e03b89869c6b3a7c2338ea29bf3185c0e84deb8966030a6f1c3db1ff9330e1d9836e90833a840398841003200cc02580451986378c0d381b91c6a02b40988eb71c5221960348df31bd640c434e8241057a04444328867202a23d422086330d223afc6fd84c5083937ae0348deb1d1e37e4058810b1d832194433901511ea3aee8d3841c9d6f01cc66189871d3d38d6661826b108202741238073003206ac19581a71bc6261c022804b1d423a7c8888e271d8637e459186151c0d378e0398cc3130e21040258ea1206644f47508ec708be3b02661ce291bc602b40988073108200640d381b919863a84025804523a600cc27d8e350d46090415e8e9f00d23a94088868710ce23d42204e359d3e01a46f98deb1d1e3a4c058902910c6042a6f9c0691c6a3efa661cea110820064025804523a601cc4c59213034e06ac1ee861509fa0b7c2578e291d163aa474e8ded058213146614de39c52378c75080731082012c02282470032069c0dc81ab06563adc04e8df31d763b0e09a8dec9d77091c039832b1d6e01a47528687088238d647a8867021638ce0588dec9bf337ac2628e8e9be737cc09a8ae49bc73a840398841009601141238019034e06e40d5832b1d6e0274019845b1316484c3408df91c66378c71a8e2d0eaa40a4804921a9bf301cc123832b1d6e3aec09a8df71bd637e46f8806723161d54856921a9d7701cc123832b15ca3ade8ed8ec3026a02c47b78ebb1d8a11d475b4f6f88b6262c34091d900ce462c44e886702153b0e6fb84751be1210603980ab10823b0c1388e9a90833b0c03980a70156052c8588f6f1082099c74d4841848e3a7c74588412222394c195904ca1db16bc5f34841a42e100c7148e8b1bda07ac7df9111016200f447d832b1082053c0d54f6f848e04c422d898b24261a047148e8b1d5237b40338f6ea1633a848768ea100e6116c89c863d23a642c48db8434a437198435e52138d42116a35dc7d10d7543b68768e9ea3b738cc23a8e2ca3b33a4c23a8e8ea3a73a9423a8e9ca34b42ac28f51399d4611fc75251119f7e44e48a350eb8cda1b4a814c4c521193aee234845f1d753b0e03980ab00e63b0c888826b014e46948758131130e13ec34b90fd048e3a8474f85d1242e186431581db09f2381c0d481a7081a12d4195802d0b9e40a43a786cd0a3e10d432c890b0ace3f748498779228e11043488e96a34b43ac4c390fd1d462f9c5f685af0b562fa45f286090aca158c703866f086944468889125a27a3aba891c6770869446601e8836a2233b0c1b8911104ea13ec74f911906c6415c3a587caa233426c5f3511186e201cc4c582749d8701cc0538ec321d7074c8734ec380e643ac4c390fd09f61a5c7508ec31d3e117c2e8862f0c56381c81486cd086a3b0287ec5eb0bde13e2875cea121d643b62348ea4a1d701cc1b8827513163a7a761c37100e63a84761898709f640cc34b8671086a12bc053814b09c61d843694ec384ea262c761509ba1363a8a853c0d900613dbe05882c1021a44441114ec39ede3b0c2348ec8a13715b475650519d4a094474550418d460902819d0331d86117c75c503388e6119c75b50298da6173c497866f0acd3fd63048e069edf11fc2338ec493171aa422d49878d36116a4c2c15721d9260e7f691da92fb01fc909418d80da))) (q (ReplayFast.packedGroup 6 0x3a847618ea110c201a401e845d0166035c03a82672322217c24b86c290bf3a84034845d0d0e110447a886700ea099c8c8914d129201a434384412126253c47b890111ea219c03a8ea310be426c7568ded0d7202c431a810d0f6a0af4195823c92933b4c6f690b5016247a2059c8611d42035c03a803d08ba252424b80b31d493aee1578e338dc623a2431c0b1098a218a715c3d307fd146e01f84c50a3518de31188a91275146e28d890d121640548498eba816701a4059863723261b0a059ce9d0d86464c059494990c201a4750843b01ae01d401e845d093a012c71981311d863a94751885f0d0e110447b90931252253c7158ea70cee137421c8539014a091c31989490a2a3af42b685ba9c673a94430843b007a127403480d700ea1174343844111ea219c7518ed50d463b5c051814b04820af4719810c9daf035c750886100d200f422e86870882424c4a7804b00ea029442f82470c66252475e856d15d53b5621d84fa9da71d547544e6985d60c8271ac6a70481218601e886109223a7a4f5c2f320d1218674f8ea3007a12344f5813102963a944308ea09c5f1cf45bd4df39cda37c4032920690c33a746f680b106da00fc262886093d737cc01e848d13d538b6149865893d7035c03a919d007a3a848c88ec31d423a747298ded0a7e13144f58ae89c4717ac2f784fc9be7035c6f98ea310be3a926f9c03d0146123422e8ea3048e3a845788ec31d4a3a7471a85be822309146ab410f836a37b2004c1110012043a4b0c7e10fb63b5476b866f0e531d9436a46398fb23ab231bcea51d3a3a6c34387d90fbe110475e9093207118762af843881671a1c330912e8007186c30e80690d2244fc2b688f311ea23dc80a886712c22404088810d0f6a18dc00180b30c7218d43ba83d1083a22a4284898d0e52202a6abc61503a1250637388e981720a5a42fc7e30fae3a6c8a68eac844b402435c40d781ae38a2085cc150b5e302206bce8b007a035c24c849b08ba23a47508fbf11e608946f98ea31d3a39ac2b7810b1d8645ec2dfc1b51ca5042e4748ea1007a11741128df31cd6035c24d8ea30ade126474e8fbf11e640542df885f021637b242fc03f098a3b4c2da841a8b7f23a4750803d08ba08946f98e6b01ae126c751856f1815042e0a58aea81af00f422e88e91d423efc849894f11f6480447b892911e6405434a81eb00d2100c1128ea51be639ac8a08e9b01ae3b0c022810b1d46125c74e8661036a394c0208151083e20dc29c80ff0b9a089c0f1917882173a9421d845d1d4216942b7849d021638ac75384dd036a38bc2df40d7807a11744748ea11f7e23ec9008ea500d210ec1128df31cd6450474d9093129e23d446888f3202a1a5406b8ea31282125c74e86c30cc2217c35a851f0c3206d42e691451ca5217e3308e2b1d4e3abc31783fd23a60e5c2e6817d1ca5035e01e845d11d23a84752843b044a37cc73585a5093a035c085c7d70fba3ab47558e691d5d035e025856f08ba3efc0349093129e23dc494887d11ea219c34a843b1c56388c753867710be035c0dc81110216087c007819481af23ec90091411d363abc1fe861908ba424c4a78e2b1d4e23d443381e5029637b4058810d0582087c754876301ae355a42fced30b7612ec71640d791ee21f4479885f0a12454406b4df39f7e23cc0f58069080601cc90c8ec31be637b40dc80b121ce069c729814f2231474e020841f0a86389a474c225007a3a8474f849300ee12348c88ec31d3a37b426280b1007e3a941b6886191d2218406b51a78d2e19b43b086d4a2ff19b436a517b8d2a100c03381eb02a2010441b80fd0319451629c8041083d44ce1ee81e4a237130c84651118d82146a769cfbf2156146274bc0410a7e170c4938925202a424c8d3841e9d2b19bc8ca4e55895e137a71cc3df076938de49488f69c3f44fc2b68e1e9c6301cc0524e2f8a7210e433b867b1caa15047694e2d8a7210e2715c65d0eae1ae270fc8f71252170244cd17b11c5089601e845d048e026c112849b0926126436482711132387c7468e910fc21f6c74a8e971cd23a6270fce1f1c5638c471787e10fb638dc71c877924421f3270fcea31d3e3a6c8bf87e11c5922667458e9f1d463a7474d917f23a644447568e6b065606ac3e681570ef2394c2b4853f180508967528e291d4200f470f822511323a2c01e82471283019422e89409cd33b1427d489988ba12442468e8b1d46091c3eb87dd1d7a1a2474e8ead1d56486c352903f129e0cac44c4225848e11741128e291c473a2c03289419d3e25044b791111d5a3aa41958e22844b091c22e8491091a38a474580650d123a8c74e86612112446c112894f1d5a0cac7ee822305823aa4711d1ff1d5d387e7148ea1007a09d470f8e231cd639a4745512d8b5e2baa81cc94f243539a622e8e690136091c81c832b209a3a7c7518e531f7e125c4798e9d202a1984020841f0a724514757503988ba444474f4e69848e1f5c3ee8e2d9d5a019c74f8eab1d5e25bc7628ea89c47026c123845d092212347348e2d1c4638c43eb87dd1c72482c71b4e699cd23a443eb87dd1d2e482c74a4e2d9d461a2403387d70fba38b43308ebd0d7a25444a790151fba238c896918a9d7b1d547548ead1d563b147574e2d9cda3afc9058ebc9c3f09d4123845d1c3e3a2c3448e9f1f7e) (q (ReplayFast.packedGroup 6 0x4c1e25792fd09bd4c1638484af0ffe417426f53038c4e04fc438c87112894c060448142a5ff06dc75b84e6a5fb19ec75b843725f703cc0db45ed8bde17b42ce52f983820aa6441862285470aa41ce82a2a5ef3f2c7e783d1257a070438c92f581f614028f5c60d23d61402979c52b0c1a111c2e391010b36440e3d18183220530fe2fe85ff187d4bc61eb83e510654bbe7c58dd308ca3e7a976c47708ea377a975cf8f1b8e120c7cd52e98b4a1522973c11b08aa13ea972d01309f14b8e1dc88c0a5c319f410d52df8c1a115428042df8e960b6e16f83b105b514ee08f873d05b9134e29d84d2a5bb1c2426f52db84520daa96cd08b0a6d33ee4138ce38e764b4a66cccfb19c60dec66c4cfb87020dcc67d52d7a42a0b62927c381249d4b563d59294a5a70f8c40e52d187da4b3e1fa8808a59b062c73e52cb915a22e416152c98d4e08fa963c53302c54b1645c88aca58701ec11e52c1a34213ea95fc723257b0f44302880aa5771ad47a452b99e121fd478652b7877607e41c1830aa56b12dc06152b38cf2085a8cdc67523361c5a958c159030144d63249134a19b1fbc3d682e5219a2022957c22b046a0e4a956c15b25571dfc29b503781f640da954c8bd058d3d3e7578f4f254f19e410a48bd911622f2952c4d10bc2187a183c3ab060d4a8e3918806a54308a416c529f8be616d430f529d8cfa19e43ff52258bfa4892949c5b50a91230614082a491630ee494988d907da0e941d182a5061223044585293915e22fc949529b845600c294cc1650a8d4a5e22b84faa52b14942d58578a5270a941d58308854f031416c82df04fe445415381f704ed4a4625b811701854a3e3fa82baa51b08d4874528b907a18ea37dc7070df6196292dc60124b54a261e28808a50f187c4bfc91512fd262629285ab0f5615244c48808a4cf182c41183df0ffa206c40e86ff24cd49fe073927ea5070a2c08f874b25054a16145928387c60b72940c723101549fe06d8030a4fb080c139527b895222aa93cc2eb064949de35a8f06a4eb19dc21b52738f46060c1b55271845e0d92937c5ef09c549b610e833c83870f24301818b0f5e070c19f926b918e221a934c6a3047d499e34f80aea4cb3f2c405526385e249862978162a4bf092c77049819096260292ec82b2485496e3d58808a4b30acc33c8218a4af1ad43af52558406494c3fa82b4a4a7080c19152518a56166a865d0cb0679493e3c687e8a49b114c32c524b843e0cf2924c37d1e0d491e03d8030a48b1c8c91f52438e161ff2920c7ad067d48fe802880aa47b0f3c1e88c2ea47716bc313523987a2202491bcfcd038148d684587a0a4670ecc15a523187620ad2917c5e109a13e563f48845131d16a620985a91f2948b61ea82dca457154c2f852298f622022913c3cb244b1eb440449219242264a911c56100aa448a109c053042548860c187a306d1482e11482d6a103034408281c1210221b4444520787b647e417051e98ce6012410b4e8f89263a3a394c66f0e513f5e03c8fd6a3b31a5411151d3a17a1e828e1c0f7043546fe86983b4821b01ec08647298d2e1ca2473c50d11cd44a68b59128816701ec059519b8c9e1e828ccc8cd232f22b41525193a3861afa8bdc04f042d239e473841ca08319fc8205179876a45463be82f6a28b19fc02b8960a28301fc1a98242a25f014c33e831f0431449633f80570871446689084a6a1c30a5c1da50d38dce0a5a85ac64f0c7e1e82858c03500ba434a84fc2612391426e2c484891315410602b8436a07300d434181390eaa438404750138b0215ec2f84fbf85560ed27b7c68322493ade02a8eb6967f099459f4dfb8ce237ea76bc4eb237d3b5646888529d9f0c6410c4ecb8cd61072760c46508813afe25886ea9d7b0bac1b44eb98d1e018409b82c1011e42e41114e97a13e089a737c69b1cdb123c36b4e5780fe2cfa6fdc48b086937de35482409beb19f410c4df380ea02aa6f8c673042d37be29591649087010c3358def05fa23bc42182009bdf14fc20f4de9809238c26f3c045014d359e2b784670885359634b90b0968301240534b3f8d3a19cc4b0c243048208647f38216929f19fc10c49498cfe085a432c60d22f9218e02480a490c301c4053485f967e2d042d38b3a8d871c343b5410d85aa035e351902e81670b54820403d8062065c097400f80da404a004c1d716c5000e71480d700ea3a84059826b23223b0c06b80b304d601d48c8869d04820af401e84990926126c22e8ea110c201a40018009001e37d405884c5007e3b02007c07504d61a7412082bd23220024034824306561b0c7b78de9087e23d447b886710fa043400781908d8701a4058803f021a39bc433856f11ea10fa004c0690d8637cc8cb843e800721840348ea101ae02cc135807523221a74121832b04820af401e849909361174831903110be000c6fa8ecb01621a448cd400380d2252400190e7037200244328867007e23d489f8dfa800701a44318d651ace37bc6f38dfb12c2000c74b486380d202c401f810d10c6219c29f88f5227e395a4a4c0691be2466475f4861816600f42498e9e90bf00f4059849309f51b0e75c856f1cd902ce06b8075007a11747508861087601a40598267229a46443618ecf1bee1a4409a80b1088223d4433810d057a42d427d46c38166035c03a82672322) (ReplayFast.packedGroup 6 0xa3c1da4335835e3f3c45c83351199500e3029402866f0cdc162484990920502a36c44709490b2645d82c8a887510c668546b8c2620727f9cff3111151060949440a8d301c413942bf87560afc19e5467879a07028e7c12b239d51961768fe4824f0df47884121824e0482a31c7c306d151860bc92faa8bf38f49618ed8a8bb07dc190545b820a0f349eb5459a1b200543e753af85564ebaa2bc07f048151560b981790061514e608837b179551467e883f0a89f23641f9544d8842139aa25cfd1038151261c28b78a88f1b7c15a544587660c4c1595443820a3162a20c1230061252e82b894b287f01ec6fc5439821a252c03f81d0999333f46649439191550f610f8ed8a87709fc1da5439843e0de476c543787be50d6309881aa8670ecc71654318456026c13c542f87660c8a090c12100614cb6206932ca85b0bbc3c2542b86460c940298216a853211c46e501f87c6407aa13c17d036e0ac41945425896a1baaa11c2ed006150867f28ffb283f0bbc32c433585860cd40dd541d818a06daa0dd349064d4f7e3e093dea83308ac09382da9093212446f54178bde13daa0ac2d9281a0b72a08c2eb2821504e25884b3052d471e25091c7094950461f187c10f7638b67fd8e2d0769503e17183b3067a087417054078782501aa06c07b0485502e1018276a81306d415d5407877e32e2a02c2ef0769500e08281c0a803190431e87cca7ff0bbc19353b5a76a0c9a9fec3b51ff60a3c32c533d881a4cf29fdc07f12954fe67f690c4a7ef014421c53f5804e06aa9f9c0711bf14fc630b81e4a7df01d411e53ed817a0a5a9f5c2b527d30c341da53e78c2e0f9440f53e582fa06da9f1c0f7036e0c6415d53e18e8e19629efc7bb0cb14f7638c875ca7b70a3c75f53d98da21daa9ebc60303814f5638c875aa7a703dc8fa53d181ee0ada9e7c7411d7d4f361ee83b4a7970a3c37553c9884239529e3c18b278b180c0df53c38bde137a9e0c17d277f03dc0db53bd8522482a9ddc71905894ee622584faa76f082c32c53b587660ae29d9c31305714ec606882a4a75f06d419053ad8e5e1cd432c53ab840609f29d4c60d09f94d5e107934785160ad299bc4470b3d1cc639887370cb142061e69080a48b0f3c92248e78a26239a28dc45f0a3541b63f7906c9edf11a47b7503d88f640f2949c5f32525395e1328e5691e311a4478489988f222624bbc05512ed4bf633d92fca5030f3c9404ec7895e3b1a7f4c5fb1fd14cd632f9356a36719c49a34ec180c63b02876c0372669359e3389336907701b46b347f380f246ca36ec5b921d914a63f986dc8367101c29440b5836602d20f6c1ed10750a260f68288895b101425653978c0a4e5a914c3cb24514e3e304917c9d97010c765534d8d3e4d328ecc06f23b1085633e8214a29711ec8a5509b80e6439a7bec08121353dc67be87d10fb21f5c7b853618c2a4e3a9afc67926c147a618b935e8c3b19ec30e494980ae2522137c26f23d1485e24c92169317020c4c550ef80ae43ba9d3c7ff0e1e1bf42f885310cb14e961e88fcf1f9618149cb81bf0f46060c2ce53a387c61d1c9d0c22d20014e7e2fa85090c490c1e183829ea73b410c8b882b2a7374d2433c8219273305ec0db539787a22022874c22921d148a63009228a72b182c1ef881aa7270ee41f552fda5fa10c29c8c6051f9e3f2c0df833310114e3e1f0812d03a14e36352858d08b54e2e2fe86229d8f3b1c270538985da491a9c3c22d0e6e40029c2c1a1243941d683a81be866f3f2c40588070bca0cdc466538386f20fca9c0c5ff0fde189483689390e323f3c86880fb03814dfe257871509c54df6311937ba0d620227f4c5a71fd1482e1ed920aa6f3185c1f2881aa6ef135431253758e72420a9b9c3b326e3080c15a524785b20b7405b9246a46748cc191536f8a1a04fa86ac07b21a94db61ec8bd2a6cb4d9427e455780aa155c93a536b8e2a1ff29b4c61903c94d9e42681c0a6cb436403e84f6a6c70f8c39d88189bf30f946fc432d87560efc1f5832d05854d8602782b104350e8e26b85f0868719d499c434186860e8c1a0535f82b2454230ec0550c394d76747860d092619c42d092170a5613fa9adc4af1bdd4d66039904ca6af1a143e886be9edf01bc7b7534fa02a4d3a9aac077014d25be037896ea6a7010c33581fea17f009485f535184560b5a9a7c66108394d3636f880f0ec61d329a4c04f26914cee336933aa6974c3419253498cf20ac410b5347891635928ffc35523fd22463358043112207fa046c45d01194d1644593438c0a0702360c6c108394d067e883ee9bef020c6fb50398906198c12c9038a67f22cc46e533d881613da99dc7670da948e63029238a62f014c98b53398dbe42ea222c8a111f2111299bc4950dad4cd602f808aa667117404953318bfe4be28bac05f22e94cbe34e8240a65b102c280532b87860fba994c48d091609da854c4652151451635480832289085618d8214a64f16cc2da8b2a8df31be43828658a64b19dc33a8560a273111c0969138a6470fbc46388daa6431b942f8531f83e607c416b531d8332067c018531b8b3e168c29585d2a63314ac2e38562a62f0c7c970531585220b72989c409081a137a988c5530b994c3e38186f70cb14c363ca879b0cb14c2e2fe922520d6188a984c6490c7a1e82912c3cb2449)))) (q (q (ReplayFast.packedGroup 6 0x1fd4a044127824e0e3495183ff040654543fa942f29f20ca2a8ac127071a080c9b982b5275e0aeaa7dc27504e61b2405352a384060e341d783b129f548c6416870b24620ffa8f9c3c72545049e09383fd23e6049c8e2c7fb238a1ff2a6cd1912829471618e8311238a06daa65ce3129b20292a0acdaf1dd2092c75753ef861a555293bcd89049a364a924c82d248547ce1fb81269abf10e489280510565049e0938fe71abe2de2803c33f1c8f060c9b04d5f824e0f541ff882d104a357c7f282ef03ea51941458ee31c8e1a8c1218025200e0ad43889338a00f0bbc107831526721ffa771c20d29c1357e14582d7025a357a723c28b07aa4344a0a864b239d357e14590011c8e3b8c92494ef1ac249dc6af4ee3a132469c10782b49c8f391ca778c5b06fa30ea723cd6106fa3422093c1271c77209460fc3d907fd049e0938b78859354645e54127824e0f5c1ff882d05920baca378ba7183e54c47128c111826303c39190069c4b1a8c3a64c1f85922e9c175813106ce556c0e281a1299638ec4ba8c1f1db20b047854c1f92ea47cc6098c0f0e463b8a164cba717965454a9f41278262049c1ff882d05920bac1da8ba7183e54f482c95311c8d307e09882eb076a556ca6595072a9238ea164d5212a322e9ca938ed927de3892093c3d307f61ff43859521024e087c60f951905923b62093ccd51972049c61955758c26207440d873f27bd55463a2930caa731e6c38887f8aa631a74a9c4f7b8d3a1b5260fcc5d186631643918c1f0656316c1be8f7b24d254c2a92c60507a20bac1b3955b29031e8c0c194808593087480b823f24d24b24961823d27de1a7403f9551020a5492093c12707923574669821f059155ce1f09356aae3037c061556f8e324af2ab6c7ab247155ae22484faaad31becab3d4250cb155962579542aa8f551c60f547f87a21814a3f92bca493316461d8c5b0d6a4922ab1c74b23821a9ca0a5561836a0acaaafc4631b9153be1e894eeaabb13cc2cf555b85d60d929f9c07327e555662098f88aaaf421c1da509781fe425aaaac2ad0769553e02280a49bcb51046ab4d819b02379409c8e3e9c8f55247234e25843a08fc964823d25861a7403f8ba71c4a5524aa85539aa721b52a41c76509f5391e6c0954f1c79389663b94831c4a517c1998e469aff36046bf81351b45531ea638b78aaa712bc280553d80ea54f2aa8cd8128be553e12d8e42a9af01cc0d251f3aa9e47cc127825129ae553e1278d81058236aaaa6c699103d38ee71d8d81049e38f2aa5d08721b20adaaa4c10516bd551e64b8c992a8b1eb491c5543888e550630684f6aa7f087ca8c8ed8aa7b46748c880a5041a0c84a9dc3b305655336a668d9aa9431834a505539841e19bc19155378d4e01ec1205525a3d65492a9ad4f116bd54ce038952f014954c6a9383c71de20df46ae8c5b29e23582a97c017025d54b628986b30eb95486a908cb8aa57303c5af94f1182554a629b85f0aa4f087ca9055259972332c66a8c332a47180c1e89229031651faa90cd0518763424a8fc3cd29e154761e7925a8af31f542bc551b86260ed2a8cc37d1821532e03994cb0149545e7788d9b04aa3a62a65c20d2995545611e92c300fe355aa89c20d02f20c82a7ec0f129f9544603981aaaa1f1a7c89a87c8aa1b231c1a0550b808a0acaa84c7a310190b2608294030e460b24444550780f2421aa77c28b05ae400407d871929de4d0aa82c07300e20742a81c0731c62540600c81aaa9ff01d412154fd836a037ca118320a9f70c84a7cc1b51fe153de7018da502663902a7acf3b1e6e1d4479c46bf88ba1afaa79c27501af01d406b54f18e46500ca77cfcd257953b61188366a4e3067493854eb8cd6239e02188e6a95f0f8ca5754e98dda1d7aa73c60125015396a248f10a9c7060c6fc535782620792383c70726ad40961f09024a9c303c415954df83420da2a6ec3b30641536e07b94b2a9b301c46ab54bf8c1a0f7c3e194bea9af1d946d354d587be51aaa69c07f23d5534687e859aa99f4b2480b823d00fe167aa66cd91049a377aa65c047064153265e5837916f1531e0448be8a98b185c1f2894aa9870ecc19354c18f86207aa5fc739103d5126a248c10916722cc44452a98e464aa2a54c3b9295152f69d783b4a04b1cf481254bb9db21eb49648f0ea5471eb495154b98e164dcaa5bc50d0e461d6a15fc2bf100d5176a2e829ea96b5144a0154b384060aeaa58c74720cd52be3a38741284151e697183b9115e51e294bc7490062473c94b54ad8a1a34faa55c7190eb152a619083b503ee09fc14f54a78ffe528c98654a5a22a09eaa51c29328494c062839300a943505c2cd549f8d661fb2a4ec4b50e7e1baaa4dd393267e4b8aa4cc447093d525e7e78105066b0cd42f181c0a92b3fb498654939fda02baa48d1c1282a1a9c16c548f84120c82a1ccf090ffe4c343a38f0b27ce1d4434c8f069297252ca1c93e6a91b1fd4194546b8e7251aaa45c61322f9522638487fca90f122c27d54858c261ce49b2548398d6041460f5389888e13ea0b8c5070826133a0b6c3af07664e22002c171000a05b2a40d39728ff3f340df5221a72e48840df547d8c2a1cf4a3b547b8bde1392a3cc8d907e151de096917ca8eb07d4a1154738e76420a81bd2bd206e4d0a80fc74b203d51c61d78320a8df) (q (ReplayFast.packedGroup 6 0x560e3098739095e4d9260fc7fb0f2a1ff433a9085024e307c09895831e22079463b8a0b28a60bac1ee927123a63fec71986e3052e4c340db801704624c5ca7d558d8f46168aac5cb9117ea0a041dc939301a24cfc15255898392260aac3c61509f613dc0e58cf2ab0b0f74ac05583983e2f6aa2ec08103554f3606281b528b92a1e25784fd0e5e2a1a938c3dd24e1366617593cc983f307c6cc558186460ed40fb827f05414ede0be90db06520bbc9db52a9820a4aa24a5c4af12954aa695494029b3336640ea8ba70d03348434043ad91160eb2abfc3230cf250aaabec27504fa01d4817557ba8260ed26cccba703aa36641ff83d32af5400e1cd9002aaf7304c6088bcb16be1eb4abcc105247155de71983b4aae70c8c1da820b0dc61c5aab0c7090ffd55467818f0b0eaa3c1a19bc3cf11720cdaaa6c07903490afe1e38fcb11860afc466554985020a7aa9fc071014954f630881d0aa6312bc4c154df85d6537aa95c4c31d9554561e78723058d53b66098b79079e092c16154db8d661d7aa4bc61103420742a10c12717214fc622984f6a75f1f0c75e53a3878e0f3c68452779f9e525ca018d08a12f1a9c3e44839907202426ccc3d910520ffa6cac2571dc1361e175955b2a6e0da2690c3cd079e3172226c3d9089933ce05f84b521c131ee6ca8d8704ae3662543c4fd0e6a196437c894b8cf6137a226c82928d506361e78fcf2805049e0988127031a11343fd87ff0e221c2c37f894b10660f8c9d193f12841252e22687ff0dfe1c2c38886ed0ff63fdc0c68203024e252c1b88389106631ec1f988dd108e2a1c30b94c525e23fb47fd8cf3064e0ed40bc8173218a4fcc13b86ad181e1d7c2868bf499e7185c10182ef05da0c3c32c81b729ca03c406f827727e600c2543c12726ad252e22687ff0dfe1c2c38887fb1fee063410181270262494c194942f03ea0ebc17782eb05da05e44198c7b28a60fcc46e886d03ca06d430b94c51fda1964a728279010e4fcc0188c0f17ea14340a080fb256911360c68203024e04c422693470fea252c8fe91c492970634101844d268e1fd438a86ff0e163f9c3cd8795024e49dc5438a851a4634446908cf30cb214349d1822d1a4a09d43d686991f6d11360c6844d0e2a536a226c79b0f2a1e74093813112960dc418e8311036e079407880df18f6425c1f286171ff651bc7f6865907e6236c4228c11275e16945ff85b70b562fa4603931d0f7e11342cf53af8c2e3fb41f28ffb0f0e54543f45097a75e1e6c3ce894b063a06dc07884390262049c0f2818d0406091c14c8833238a071c0e58eaf1e36399473f8e49174e07a42009353008601940a8909692971e6c3ca879d031a080c093813112960bac190951302e6079450583dd24e243148e953f1a7e23fb24a5c94b0fea31ec93bd4531e21252e63d9453275e063409381310ffa20cc1f988dd11b6211c42281e51296185c7f6494b8ffa20cca29879b0f2a1e1c101813103ca4bc430b894b1ff653b41d982b929fa4fcc13c86ad24ee1f9ca8ac7a327c64f9a93bc6ad1aba3524286875d0e3249daa76c61707ca080c1909513076a51bc0b98659218a4fcc13c94e58d2e55329d7c79b0f2a1e1c0c68203024e04c438594b30ffa0ad407880df10420ec40f9828f18f64ebc1b88389280e07941f988d711b63f2c4228bcb1416304460986590f5a496c3f48809180e16942fc931d1bca114c299859aa75f0634101870b056a52cca5c93aea5eb241443684d1027e12a497a54bd87be0bac3cd930d27be53b2a5dc7af287f149483ac60320e94f8e39f9550a4ef4f9c34c94252619322e3568278831b06340938c8b1fce0e52645c131024e07940c693e30e221c2c37f839505d60f741da8ffb238a4fbc3fa8833064e185c0bc81731fda4fe49ef90c5287e0dba635cc6b192a322ca5b8c98a4bf49dc752925f1b4d4f8e093813118f607940c687ff27c633243c3879d0f360c6c18880f1072a0ad49fc8b7906e20fcc46d884507ba10e40988c11297a1ab435b94e51bee479ca5d95152a4f12842e9551981f604faa8ac4a317d15396356836f0f461fa42d294e524ef49dc12982591d15539609880ad2a9e01dc24e54bd8fce1fb43d185a506de37dc2cf8bff0b56301a9fcc1c9033a065c9fc54bb9c62553c03a836ea8930f8c4195409888e166a72dc1c92ab532fe986803104760674aad42ad80e201d416b418d831a049c0988cbf03ca3f947fd82ad062e0c540db8e5b226718547f64e5b9cb61bfc1458ee328ca0484a7e930d04720b5a65fc18d024e55ca0c6c18d055a396c3fa8cbe9cb73324a5e8d5f87660c5415a4cc985760c7c0db42ad8ffe0ab41d98cc92ac20ca2664c31328110ab61da82ad064532fea728c7a991f4de484186170d3e524a63dc12717b531dea248bda8d0354ac5d3418d824e04c48998131024e0794a8a83b107ca071c0c692f0847f04cc6ce418d8262049c0f281b90e1631ec15a82b727a21ffca2981f7041e06d43c3879d07e63c247398e5b1abe236c0a88eff108a063463b8c8f192e326429f87ad0fd106361f988dd114e32fc10e9017047e4b2412f825d1e021a04787847d0ae6063265fccc909863c0a63dcc7b19e632fc10f88211a4634941be94baaa2b0ec41d787fb0ffa53e4ab08320a9f30c7ca04c2b1036d4a8e17592530642) (ReplayFast.packedGroup 6 0x14042f8858f1305579e4129018abcb0eccaf1c7ff0f361e5486982d9045a529aaf0d0d32951577e30283d1037d57763ce87fea7230f449c8534387a24d0aa63c0c107aa20b41ff838d02623feca4480c1024e1ff43fd86f7063a0c440db83b5052203e400e8051261a04c409394890ff60c740db81ad1b5e531caedc6c508921282aeccc1117fe16dc5f455d7a8a62f6aaead10d21212b16562860d1fd9574e30b812d2ba312bc3a584fcab9f0a440708deaab9b03e40db55c3818a570aa64d4c917b5572e3068c06ab9319cc3378328ab8f111ca68c60d29a156f609695bcab8b04b439e92c0ab8705940db55c1843a56fe38c80fb05b556f639e82daa5834b0416d55bb8c9e191c3e655b78b8e14aca15c4210ac54a36adb82eb251a0f6c192817902e656e4321942b21d207247f655b980620a441da55b787b607c498f81c52ab54a360ce928c91c3238440555b5ab6205e40b98121262a0b6c11c8030a8c7203ca3155b385224ad2ad8c1f303e20b62ad7c235251a01e416d55a5896a37ba164c2c916f156867848e9b053a37faaced3e502fa5642acdd1cf05b548de95e83d10c0a48daac5c2591b3951a6115946905b555de190958f042d53b6363876aa97b501416c822d0cb14a6e8e782d7256a4a6aa54c22d05b5518e1668366a80f22dc4b850d38e861d2432c43399f9655bc3f783c9035e3f3c7e59343067203ec466827f05b941be84b82da9e8f06740cb80309ac30ecc0969361066e01fc16b4339879618149cb8339037d32566b088071ac20f2c6834c65809a013c194433785ba0b5c187c6a304850a6e05e90d281830a6c09381311e8e079419b861707ca03041758389076a0c3c0db831d06321ffc3718297003e02f48ce8df9230a0d4c40f91a724be2de2187c1311e8e079419b83e501820bac1da827f05360e240938ffb191e208430b8ba706e2031471980b912821ffc14b881f06361e743ca879b0dd20d541ab87c3232a17c46fc853701f62f6c01083c107e6553c46b88dd24be22e44368c65192a0b1c09f875328f1030619b81311e8e07941f28ffb191e208430b8ba7024e0a6c1b8940707820fcc46b88b920de06dc18e830f0ffe0ed4376827f0dc60a5c00f80bd018237e42f8904d0b22207c38c82c707e6237442383c1181e1d6c5c8813528f141be14d8371024e501c5d383c1018a518c8378087053604c47a381e5066e0f947fd8c8f024e0e54a6288210c2e3fb418d87950f360c4413b83b529ca1b4c4a0930d103e1ba4aa187cca0df031414d837102623d1c0f2833707ca049ca0383f311ba21b45d383c10c2e04ec07d8df920de518e3ff86ed29362e42837c79506220ed405c8941052e207c32386e920de1f32a03cf4717b54b161f28617103e37e42cb84fa866f04c47a381e5024e0a6c19b82eb07120f741da92c50ffe38cc37181b7052e007c05e8d81a33a35fe6bf8d81026604dc70052c585360cdc7a3812705d604c40f283dd076a09fc1c48ba706e20c740db80c517b60fcc46b88d91f9622e44578b9107720a7ca038c1307820f74a7692c52595501e1f988dd10da0f041ee813b01f6525c60983f311ae3f2c965cc1124b6301a962c0fb292d0cde5d3942105024e8c7a3812705360dc45ed8c111796304c1dc93930f5a1fbcace88d711b60cdc4228719258a56941b887870fea1f9c356876aa58b1ff4a44958a991f1ff464786df21053d1e14d812707ee0ff43fe87fb063a0c44abb81b69cb707545ed4e57808a06da6b6d35b0ba535ae9f980a6983f1b443b74681a33a553c0db429bab36049c60f8e5b0d020f9414d82eb076a09fc5c88d6b17b60ee41f988d9115e2e9c1e095a10ffe1bb4ac04d6b85d656546b585cd07ca0ed413f8ffb0c2e3fb463b948f1ada1ffc19186ed0dc6082c9ef881f06d20d9c38c821d1cae3d1c6918cd307720f0416292c52b0135b61758c77291e49c4aca8d6b07ca0ed413f8ffb0c2e3fb4a5e86e9052a260c0188df92ab605cc07d821d036e03145ed8ba729520f049654d6b87ca0684a31429b8d02396c1f2959b024e2e4414d87ff0dda2f6c1dc94072b32514c46c8d6b1ada22bcac082e310b60a045d355a38d9209d214dc127183e396c3408b9107ca1e1cad183b9280e5664a2988d92572568413f829b076a0c5474d55a3ab362f6aac2c52b0ace15942e391709cb7566c3408ba72842568c72d87ff0dda2f6c1e083b92b324cfcac24e5b8d02568c1ee8ffb05d60ed4aca8ba7183e566c093942105022f6c1e083b92b32236445793cd036e05e40b995a10f2a0f741758c77141649c401880bd052a0304a4b930d0a6e08c472d85f0ab5b1eac92d85252b5724842ba55a98c2a0f747fd949719e65104ad3c5330be1523e0bc948eab472e9c60f959b024e20cc9d18bdb28a6568cad2c7ff2ac2562e376958aab47568c60955a19ada5682ad1cc1f2b36049c5d3942105024e8c5ed83b928a6566446c87ef2b431e1c4578d6b2572216c17193cd036e37fc98b829d1d35567e1fa9598ab3b1fbc1408bdb181e2f2c1dc95990e460cdc46b558585d65612acdc1d50d0304c434081e4ab330ee41f84681974e307c41688250d01565e3069552ab2b1e7486d53bb843a4eeaac9c1ef03ea0c8a926c4fd09f612d49265591ab1e45ec19052218c0a0f447e78fcb2441563e190867d0649))) (q (ReplayFast.packedGroup 6 0xb5a725c2f1076938c67e793429c1f09647834e099f9e3f2c91083b31a4937f602394ca9b0719cc15d491ba646246a6b0c3bf07dd32561ea8c949a4b0f4481b4c9585163252691c3c9278d3256ab1874b200129fe9649269103d253e02b894e94c7062c301833f24d606fa3c8c09517711e3e00c8021014918d615b82b5009e37d22d4c04f009a0c82164c82128e504ce3c886350f1d049e7078db30266392a060c3b90541025604a82c90b52030409881e507c23fec09381b702f205cc09088330c2e3fb453195b900620ecc95a4a6390664fcc6bf423f9bfe08fc71e412794fe049c04a82c914c616a4060813103ca20cc64a83b31a3b0f848134c9587c204c4ae98c9494ff0b2453f4d19a7e609e2683c74127c12b4eaf5950101f129fe098809503ca16a441986171fda1fd43cd879514c603041f08ffb14fe0f84af24a7f826202540f28a6301820f8453f42c994c616a40608131012a07941f08ffb024e2b4cab087ff0e061bdc3b194191a0e32540db817902e656e432a82c8992b06d464a4d0787c20ecc17682dd297a00740904c95876a0c9c148820901f12b4e04a80c114c604c40f287950f360b22531c5a9018204c404a81e507c23fec5318ad305d620cc30b8fed192a1ffc55481b702f205cc09095b9033a37e264ac6171fda0f8417587b71ff61e6c98694110e8e4f9a569c131012a049c53185a9018207941f08ffb29922b4c0db817902e6048441983951bf237fc71e8e31047d2b4e56987ff026207941f08d6115512b4ea64813103ca0f847fd87f510660e5430b8fed15a606dcaf78317195a1edca1c4ad38c2e3fb41f08ffb15a52aa60da941a94c704c404a81e50182049c09693610e7a298c16d92c106a64a32531c131012a079430a8fed01821cf409685a918ee208409383e11ff61fd4a538a63270a2f6c1f988d71f96304c1e292ca94c71cf41f08395204a0eccaf68c948b53049c0608095026207942d48a6307c23fec3fd87fd210a1e543cd812d0c2a3fb486995e90e2e1b8427e4a638ff61e6c3ca87fd02625224683802b003a298c55480f901a23832683c3e11ff64c3c398822d0d8e56d416d81b7222a1f3c1048276859318547f682c88b531fec3cd87fd018204c404a81e507c242140938d0705d61edc2d48cbf0e2d34461dc82a4997f04b49b08615270a54c22d4c5a90ffa1fec3ca80c1026202540f283e1024e1e6c8428d0723a632fc18e81b7018a09fc63b86ed17220ee415288af289d16a63fe87fb0f2a0304098809503ca0f847fd812729121e6c8428d0723a60a4465f831d036e03e400e930f00a206b46478d251a22348c68c812d26c24e14aed91851a3a173468687ab0b5132fe06087fb0f364214098809503ca0f843ca8d0723a60a4417587b7024e3fecaf681b702f205cc5058cbe9a0f025463b83951e2133fe96783f2992b56d40db4ad3abda2b4caf887fe95a70bbc1d983af0f3620cc869949085930f8481295bd045a50ca04ac0c107aa531c04a83fd070e0e347fd81d50ff60c443db83b520321fec060829106360b246d78f35179604dc724954705965052164c7fb063a06dc3fe879b024e1c5ca308795018204c4aa7802500424a5c85f40958182579c06083d51ff6025417583b50522075416490e90452523c5698c95036e05cc018807900e635fa64ac0c104522b4c17583670f4643a40c1948f02620ed4148827f0f6e3fec09380c5036a03e41929421261a1a64352869f04f60b6c04380fb095e13dc2fc813b10d221ac7e78fcb115e06f49e68c5d07322022164c09505d6049c06083d5076a0a443db8ffb2bda0b22569ca412a4a2b4a164c12705d62b4406083d505912b46abf87fe859306dc0b9817905d603045058031261a08d4ad7869f06cd025604a82ed07660b2406083d51ff6282c56881b702f24a6a568ca0b012a0bb417783b315a20b2406083d51ff606d463292470652082c869409595a21ffc376812703aa2e4416480c107aa3feca639595076a0c94191948f2ae60a440da817303ee02546838dff095e13847818409209604d409c91cf0136360a04acc0f141600c402d822b012a1c64acd4095812a325461d8d090c0a0f4495e923f132604d49a24c9598222d7c60983c90c0a1eb491f8135247102566fe8e09054622b44578fcb12d21d6c3ac85130fbe197c04a8c9495a32b4416480c107aa3fec8b38cfea57308ac04d8272a2cf0ecc3fa80c11416578a67fcad103aa0b2406083d51ff61edc1da948f052233fa683c5d32bb23c1267fc79b0182049c0988a0b261a08b467f81b7262e53ec13a827328d2026c6b24cff824e04c407c84af0f361e540608a0b21a60304505930d045a4ae416d80fb2bc230ec6838d0924721eac8b38cfeabc330445af954518254ae698691cf295107360238272824307347f6812094ff3fec09686151fda578471642c981820f547fd8127059207545c892b90ffe55fc17183b305de0bb4af881b71bfe05e40688bf50e1e29faaf8c1b526920ca295cc12715a20b24a6381d5172203041ea8ffb0f0e1e543cd87f5257257bcaf682e307660bb4af8946114ff29fc16e8337004a434aaf8cc0f0dea2fd2af7c1b7262e5682af6c1b52b212b460608ac587aa0ffa53fc0fb239e290453f8ad103862b12af5c01f002a03e27bfc7cb1efd57a69b08615095e) (q (ReplayFast.packedGroup 6 0x53bc5af4ac380fe40b2560c1d5181e2e9c1e7953492b306dc89782b286930f3ca0142bf8c22449a153c3db1c110a0e3c88067012a0a0c3fe86ed1e9e07e45c8428380ce2de2110d19d008e00840c0419389ba15a2033c0671825044e1608ee880cf091c15f8067012a0fa49238bb880cf0a9c1f4809500ce044c0c9819587223c420c9c28b07d204c4905812d03c9044e033936b0ffa1fec15383e9012a3c441c880950dda0fcc46e88470226235c7e583c507d204c419581e507ba18547fd8fed181e064c92d81950342525c73f8221036e03c41578e4b2881088609883e903ca06e41db83f311b222fc14c878702ca18741858f1b26a6063e0c7888e832b332ca5b8d3e8327334ca5b8d48822732d467694b719cd03361db830880cf0a9c1f4813103ca0a9c1f48f11078a1ff40c983f311b222bc46b8fcb0ff602541c880cd0452044c64e83b900cd044e15383e91e2202541c887fb0ffa064c0668229078a0fcc46c88af11ae3f2c1db8066819b0fa4788809507220f741958d7307e6237442388d711723f2c3768675078a3484089925b1c662e4467483f311ba211c46c88af11ae22e41db80c7078a1fbc6658ac115861c8c72d949b019a53ea089ccaf12b2334a033c32b07c23fec0dc82bd0dda19d49b0812d0c2a3fb45c880c700ce0d243db8717095e32fc845960080cf3bc47268ca10442019c08940c78506031c1524193854e0fa41f988d9117e235c7e587fd0ff61e1c1e28095026233b46ae83b724b6354c0c981e5057a3c440dc8391065608a40d08ee91cfe3284110806b113e21f40ca82e702a20c220c9cd73078a0fcc46b8fcb1aba496c6a9809519da0edc6568acd11b21bb43f78cd118b2396ca4d819305c6031468295a9036e0f740bd8d20913b014c15948678c1a4e92089c89d10ce044a67ec13107d2079266ac1a126c132863478693100d25360f5894d044131762838f3498b711540424c59878a02546768cd118b20edca5a495985022562625c50d1e6930ee02887ce98673f2c0c985e5244d30ae29885f094831844ad38de4947f1a9484e43ad8a4a104c2a242a7857e2f6c04a8bb9279a0754a4487fb0ffa19d4376870b075a2b141b883d51ff61bdc3c38b5f035e34245e582e51826282c6088b910fde1eb41dd8a3f115e22fc42d830904fe05941da81b70efa196439886c7045a0a9a51fc605131a2214462880d2686570419e43ad812a2ee451f8c2b14820b943f781af259e0eb45d38b911cb62212520d2cf196233545208d4a98574b3c6508cb919fa290614083bb01a249dc8cb4a3fa59e04c451f8a4118ba30cc61d8c5b189630ac3f782e50f5a034414083bb233235c46b487cb28721de4a2c860d0d3e4932684c3c907a2342272dc2810776216a66ec63d0cf255f21d6d2cf28062e9a15fce5b26ae1ff437687fb0f0e02541d6936b0dfe4f3415f867507aa0a2c7fd9547076a1df432c822d21a6400215fc09519ba304c81b952105ca4b3c6078ba7200a0afc08292a928060e744428889117e21b418495c326dd40163918c5b189647cc2869004875b4f341d683d5182602545dc8b5f17962e4460883bb21990eb69e683ac9c6737bc9ad84b50e2d348633a87a10c9e0bcc71943ad98260eb46908ba69c6738cc1da4d219a422d7a719ce33052e06dca21c017004e06021d6c09519da341417283ac9a434aa41408b90875b1fbc04a8cad19a2510c6768c5907760a046909343035e0eb2b01c0f1036d58061ee9361025a434c0ce819705c20a44149902100624bec38b526d81f649b2a40c3db04520f4430290e929020d9aa9acc132a6a2e9a17dc8af10b60bec15049598e46539c40382c5058e1d6c3ac81030a262562af4c2052bd13f467e88d60aa8f551c1da491b86e6246aaffc67b0f4157f60148023025d57ee1ef86132bde1cfc40f55f98b6e1fb2390c7210d5e1d72afbc7af0b561fa2afac6ff0e224f7aaf9c52d0f9957be309865927be1d1440f55e981ea0acaaf2c7830a660bdaaf0c3731ac156f61798366ab7308a41ed94eeab6b08a41ed900091c30f14470559b8a6a1e12ab9cdaf1c1a04e479a556385ea0ed2aa3c655005e0bda865c37721964e5aa98cfcf1f963492a92c7191009351e1db94c0857f547c6a3419385ca0afa0c7c8790326002c0c754c783de07c413a4cdd99de33c466e87ad196a33b439194c6aa030ff4785543ba8762332a7dc3ab05ce0b1c1628103026a20dc3ae889b0d12462a15fc7ef0f5a0afaa63cf512a1e3d5a718ce3111ad53061e294bd87020fbaa48c8d71f96496a866c7ad219921be43783f29917021c0fb8c8aa2cf09d48b3827aa48f491c5ed526d83061e8c38c8de2a19b0f2c1bb82e5035e18149cb9239219a263c07d827f118e49b416b54698dda518e3c387fea89f1c6416c54398ef21f22a10c2371bc5504611b82e0a7c30f7ca6053cd87a60e2c1ff52a9879a4aa29e3c70923e94e8e2928546a68b20849ba53238b56493a970c77926121f22967d3a319720f2c66a52cb8452378a960c22924160b6c94dc3b328c54a361ed822907164a344458993272e4af43d1871925ad4a361c583d10c0a4d0c0df80fb030649ae90583b321d1491e1c08c10a30b14bc29682f6859f0efc9c9429b859e0a6a8b3c04925c1412e3d1926ca06f30441bb8bcaa04f087413b435986b2) (ReplayFast.packedGroup 6 0x824a47827d04e60bac363902e962f2b1c30c8b2b162e2a3436e8b370c1a4cf481b882d03ca048c0949455036e30ec81e4b2ba8c212bca0f87090ed52c5e30c885f158e174c07d8821105a079430a81230252072c99e8ffb1e5251540db80c52bda0bac67a8b2b162e140c58c8b351ae62cba58bcb17164a2c8c59685f7261533d6a5b851119ea349c6958d2d1ae717cc985485f8c3220846b9838d07122b1c2e981e5038a1854091812903963fb47fd9455036e217c27b95870bde51d42cd80510dba1f2c73c8f3f296a3c7c2b98be690bf35cc1c6861903ca04a40e58ffb024618547f69455036e04b4a0881c5158e174c2758ee108a62904987805128c2538442f90372079551e2888be29657551c59554e19e523ce478b94b509862f8a6b9c3fd1ae540f672e8da3207a3c52a0fc76709be3dce33884369ae73dcc1ca861905d607940e29587025a072c2c68d729ee70e545638f72a2334b6400c81732c113dce17586192b0e3b8603e89871dae1daca7e815b0032582a740c70b0ed5347e7408f7306763bb2483c90711bd2b1e56386d11a3e12843b5941f2795347e30c8ac70da21dac27584f1088e347c9e591189a3f082413e82771a3e01543fa82ed064d341602b8ee0958f20b456396111a0a1c2c3ff879b29c212849e98438a9c31c2c36287ff0f364f4c6648439093e1e543cd86192c2a5382552c5f50be62a92a70c5cd03ca183409481cb267a5382b0ac3110b9a079430681cb267a4ff2b09c5f526152b1eb088d050c322b1c25084a50ed6173433b9543095e10e2563c7672c22341441686190ffe584c0db87cf095e13dc55ec61503c92ad655e85af0b6a2ad255ecabd0b4e2b1ab09c3172b0f07940969586ac233414a0f560f80360074b06d30d0ffd507e00d801d02f206dc07880512bb612843b386cb294e006c00e95210c2a561c7e2941eaa5317f49be42ed85da0bbca94560b8e161c24b04c7cf036d341630c91211a09581ea3a8325064607bca2a4d05ac0e34143b584a7279719dc38484389a0b581c223844909e213ac205876722b24b643ff802d02e606dc98693cb1a09581e30c912128c205e4b03876b094e3b240db560789d613c422380190ece4b662f892d90ffd58161e883c917a1580e82b8598ac03060c746427983de07c413c53f783de4fdaae0d043065156a62ff884d0379551e2818b32949b16e45784a21944246fc526553581d200c20bbc2ed02ed0aa62ff82a9037954be3cb9068aa43005c00a812ea25b44b457850399e6e380c6d28ea31dbe3ca479d806120712a5e2d390f8951b2a5c2dc85b515192a5e54b85b31579512e01681a4a7ef07c413953b59f3a3eac2388dd0a31318741914ef9a31213da777c67708613b2633b93f69d670ebc1934e9387be1eecade4e8d8bfe0aa40df4e398786512a6c9cd930b5e16d45fe4d8f85d638e26c5c5fb0c4531ee5b68b7d06f62dba128cd8f04a2362c126825918f509466c7825b04a231ea6c5cd8b04a63a326c7cd8f1d26092412a8c7a9d273bbc1258db69b1f3acc749824f1b1d3a4628885031601365e7648e91049a09646cb4e919b1a094c7484ec99d9237641258ef896e32dc42dc8b7c9dc3014402a93b49b27302c2d38c029a3f099c2e684a69a37346c76c8ee104b6364a68dcd1b1b4e09446ce4d1b84a6093c7834d179a36347c2da8d16a9fb116c32485368b1b163476b54fb80f201ecaad54e181be3feca1182ab29f9508e7fd942307693ae672094b51cbe3cec6d28edf1e5200dc75c5327922a189242fc85f088e2cde9938b3b0b722c9242fc61910be16bc2da8b36a9b70b0479d470d8e1a4f4aa65cb630b6a2d6aa64c6b70fd952de2859302a96b3ca46d284771e2d526e79c8e03053a3a8aa4bc5b516e951662ff83c326cd504632793ed2809500e7e793f591ae56629ccd34103814b3e1e6933098fb142c63e52778a160344981524b878e492a68dc5af0b4e346a930c0eb03c9491e07882baa44f2f5c2da8bdea3e72e542d78b8ea37f17fc1e192f8a33318649ab51978bde140236ec6dd181616b45f650e3838a51041769260a13b2454313484990920fca81bc5110a162f8a802c5fb0ae9007e00f93f49a4b3f2c7e7828b07b634927a7c50529b538ce67381d09bfb077c5764d739bee0dba6b8d07b0ff535a611b874905b5357684c869721c5352e1728e5a9a7f09041b54cb59a7e206a033ccb500ce0f64a1a806707b23fec3098d3fa0ee1a7c39f94929a4341648ae4d0987160e3417b4ac1abfa2b0432c4d0589be1f3a676c0712a5e029a674c6790435339e3c883b4996b04c465a81e499a73284aa64cd1804e0bc48df4cbf840a538265ac067191f0f947fd8c8e995b0d5c1c8479186ba1e4248dc3bf123508660248df5043219e43fc4ca1804e00840974c6b9fda4272560d0bf005604ba531c4f309391e460ae838f8f020bda141c3c914c5019e6098791158204c40f28283012a1fec3fe86750dfe019c14583e1076a3fec3be83e10c2a4d840968fed02ba1964869941105ed019e3fe86ed00ce2b0414187fb26d604c404a86151fda303c1c783dd18b236bc5ed8ba7078a0edc1f8872311ba3d444239135068631ac3ac8c9d84a63ba21c7c38f29923c4262cd4cb1bfa580a566c0f127312b061418067012a0754560828b07aa0ed41ff8393068e))))) (q (q (q (ReplayFast.packedGroup 6 0x45c08d861902fd156e0a393e482ff1d9c38487f52b2655fc0bf85d30b9a58743068b2a82ff156c2e8860d0a564cf496c817f28e92886088934b023e047407d85a50c321dac97c95692bba586c2e985cd0ffe1b4436286cb0c1a550c3ca933d1f8a3ae432c8cf3077a28c40a38a20946317d42f98aa0944307bc5109331148a28c451183852b414d2e30c84fb26961d9cab4534b8ed613ec205861922424d2c13c827b0d521bdc3fa93b6a69704443b5814d0fea57c297cc1df02212ade0f8926904820bac012934a95232adc54985a715212ade2d685b3156d291e30684fb2752114c25a8ffb2c3128f6257870909be47d4074876b0ce2051ca4384369453570431192f9127228f45148a49148e3f2ca8e561f8d323a42b0dc4af0e12137c8fa876b2c363b863388ee0ac3b1dac3fa9593064a0ca417791252bb61284205930eac3712bc3b5849509bd57369128c38ab8317f42ff85fb18ad55a6aee9120a31344842e984a1224a462419055678cf610e2967c105259d533e2fe85ff15f552d61d892151d7a01fc8735467820a519a9ffc3e707694df6306859aa32f17ac8cb537b8102116a996c40b0e061bdc3fa95f12b2650b413d86a90cb13ae60fa8eb8a64f07bc0fa8320a04b30642dc8bee9e434ea422d4111905a0442764c4dd1d913ae61d982ef2acd04460889368990f17d42f98c868413369476f8ea304963ae2088c20902221d8c39a872f0c2a2b1cb0c4f199e3211947904d059e6e369412d8f0499eb34142194a518cb20a3cab447d999ea1f623e7c5f316e908263e7820909f51f666df94b51bb1082608886150f9e13f425a870b0ffe1c2c3b58ac70d365252088c11114a21f3c81287d90c3208241eb8d570ba2162427d52239b4e367c2318da084131f3c81287d902221864aee876709f6082491152d9ab82159a911d5dd0ba2162422984551aae091413d96088413185427e84b709f6577437b879d041146f631e845aa04b1f3c30a81110fb257743ce87090ec613f42f7922313451f6608887cf0fb1268e2f785648fb31854aee879d0ec613f427d85ef02fa1594244856682231f3c30c89a3264e075430c87cf13464b643b1861509fa17bc99684fb0fea1f640f886a90106044498791bd28591f6681286190f9e268c96c86150ec645f43b3827b0fb140963e7861507fa268c3b1861925b213f425b84b509f61d9c3fa82098c2a45f49968209204a0b6c9b083e1263e0ecc84f808328aa0c9a104ca4b052e36641ca827706320824ae652d98ec618548be932d0ece55ac96c84a7264f1d8c89084faa5b31fd49e59125003601549ff930ea4cb4c9c4c9521da6f618926f8d265127135ce2fe928898ff40c490e92c898f312dc27c4c3b875e0c8a525d017270a262a3eccc3b0fb129062fe83c5077241e23ecc8210c2a1f3c3ec902505b64d841f0931f07660a4403f8b2b2bda06da3ecc7d916e2364c68d9385299d1f6679b8f051b4a3c5c12d847d18f231fc6428c83078a17cc2fe87d926f9268e6b989a327ee290439a872f0c2a5862520cd7313464fdc30a87cf09fa13ec3b584b50d3658624d1c9a30e5e1cd43b28d730c2a20843ff8a4b292a16945208a8c94973fb43ff879b0f2a525485d81f31a3636645254a4193461cbc39a87650c2a12942748447223200b496c49a38c2a1f3c27e84fb0ed612d434d8d730c2a1f3c520960f0ffe37c43cd94950dae111c2478ab5282e53dc4d15619a92a1ffab0bc5fd078a41e2b0ac5f52c2317cc5f853138c4e47de26a83f29ae718540ea87ff06361e543cd8fed1ae61d9439a872f292a42ec0f982771b320e526b9c7cf0c2a1ffc18e81b714821daa57fc027003203e2520d17d09fa13ec25a84b70d36583c07c47cf8f9e1d8c27687350e5e13d45209119158f07bc5634a539a362bfa520ca410f9e29463b195dc8ab71294250855b0ab2102421494750649292e5298a51149635cc52a4a418f9e13d4397873509da1cf43b18a412bfa44662f8840f2c1929063e7829b09ea1cbc39a84ed0ec6072c0e283b51ff64464a30931314820bb288cc1cb1ff607142f89119081e583c52050e3a24a128242fc3c520d91f3e42f94b70f9d40de03d90368f9f438c42f91f70ed64f943ce87090f9d582e80b827aac131e74af893e4a3ef217c3b395dca1c7186487191f6949b293457241778a5e05daa97c2ef2a5d561e22486aaa27b11f47c450e38c2a217c99e90e3227952de38595dca1c7072c0be8acd1ff6438a89ec85f0c2a4cf40e5812d282252dc9f2817d2bba1e747fd95852c164c3c89e80512bb552de9f2817d2bba1e74b0580510ad1507e4d98503135d217e416885ea7e318349f84ee180a210da67ad41f1f2211947d1485f8c32217c0f24ac783e60ad242fc1290246185430c8ac710be1c2c0e581c51ff61ffc7f68cf528aa357c078944102c617bc2998ee0a96b118c6e5541f88e211f47c14d0f8bea17cc6874cc58bea17cc6624ee19dc213daa0bcf051b4a095475147cf98ca1f3a838d455036d40f623e8bc2a06f4b0c71a8ebc965f17d42f98b2e9d23505c2d14c7d8a22142c69385b51a552bfe7488c7d15fd33d60f28123165606da61dd043086241c433d832896573fb4a2a4b179e06368c1278edc90bf2b1c595885f162e4fdc30c882d03ca1854096812302524cf4a2a81b70f9e) (q (ReplayFast.packedGroup 6 0xbac1c38324ac330bac1c383d306c9583e5458509152957c628a89b2837b03ec0de55b3879e37c2ad0c2670485566e1e29528ab27142c83c55698a161892a93d06b0c3d4b76206840925b952f63048feca94f192c32186d2a4cb182c4118630a37745cc4f84f1f9452235a3d9c7b31e3d42961ea90a4a2e746eca5e845d0c96190ca9386d3237611748b99265297a529ca9351bba97a118423991baa4cb102c2049264aa4f102c20495271f0a11fc7c0552788da119c7c554bd8812549ca5e555f8c0e18c2960c3df2581549e794845f1e2d545e8ef8546a9b7183c2f85173a2e6536aa70c31f0575536e205840929b636fc6e5845f1ba1536e205840929b611ac23b8f82a9b7102c2048f8908ca3e726b0cd610c4d46ee2058f1ca2e745cc2058409237552f62058f1ea96b11f4aaf54a78816529c0a49482a2e711ec8b954a7804a007405353ff893e4ffc24e54a38292127aa4ac62f1f1d521e205840d0c2a047427c4a17942e16bc50153ff8da20292911c9a10a1628e28fcc73909ed45ce2058409090211bc7c047b39e7e15cc73c408f8906198401d841d0f66023a112c36d08ea08921a6c34d23f1430636f86e305b9191e31e86470e2d023e02e81370906023a85cc037049e430485c91728413082491153cf9e56095c78153cb8086107a9c0c6a5128535362858d4ca697171c892521b892202aa8d8c1452a9d446e0348978a013446c80486870eae486a767c0531d9d430612790c0a2d715ac8b4514397860dec5e94a3f881628fa88ed16b228532f634d827a997711f488e4cb7997632dc3d58cbc8d8301c48d84521898619943608520815301d4024826301513f5633d8fd4a1e7198423190f286b30ecc1ac4d6189aa358299ec5b50be64e2a997c3f1073a0b1a996c72320d94be61e185ff20f14b661bd8d609b23545c12782491b21499697c92650876119c96c44e781da139a97ccf871f4a11cc96c52f784923ba2972c1391ed94b667c784611f4149967cb845f1f6148762fe9265251146ee6cf84611b4134a62ff862520d64e5a598cd291652140c5984d298a22142c69451b99802303c2d98beaa31317f490e4b238a1e1454591511987620ffa7eac5c51fa938c671883f282db0bbc869816ca1c71d6c85fc847127d42761c08a54a07320b4a444f21a13a237a40cc3e310313c6631384d529813afe83586269b2f1d1430984f698ff1bf475f4a9186f629568fb923a949f1c3c3cc87fe948f0f4492d4a3d876e52f2518c5fb0b5e188a3ecc07b265d103e79084fa863354dc63f430d879e54a2104cf1908fa11c4789417f90960fca06cd2f9022205fc410861901b21d9c3b287ff2bba19bc18e831b03a628f40db80e5028e10e427d956904121b441c4826905b60f9c5238d9329c1082627d869b08161ffc33795dd0dae112c2238d93041207c4a53932e81b34be430c8821022205fc06c87190e7a1cd439787632c1e1ffcaee831d0f360c6c18881d3036e03ac076894108720ed418a84a7077a0f9c1c4834d069e0c345468a311b2e37c452a430d82221d8c3ff879b0e5e1cd4b0795dd02fe0c740db80ed0872129c3ca831b292a4eb43068a91081e365c52740d9a5f22084088817f0ed61c2c3fa83190fb203640728147036a074c27d840b061a0c9c13b808328e90c361c48261061a0b6c75d93fe9df3159c2b2848922e13ae614993ce9d030494ad94b2b85ea566a55bc74329452aa61e89380860f0eec1834aa58c1a4b92514c60525ed26263008988807b01e401e47d98ed60e541758aa8881f129c207840b26fa2a443ec43198c324be441081110ed61fd437b870902fe05349f281b701f6047408f811b022e4fb418c817923024f2c1de83e7069a0c54253838914522a3481c4a2982f2271c595860d1522365c6438a28938f5154a3a8326862b4484a934279885205dc018417f822205fc13c87630e6a1cbc56380eb029a13b427a911884f304440bf80eb04f21d9c66487fe84f33a040bfc11102fe1d8c3b2873d0e6a1cbcaee87ff2c1e09e427684f5223207c49fb8d1b138509e63cd8619029a03640768439138e09e413e930d292a0c54205860d2312128455249c7836a1e6c3ca90bf2bda2adca3a8d1b138d37c62fe8df10c45156e3068ef884cb0f141e083bf197905fe13281110ab6577451e817e8ab7102c3fa95930ab6046c08b814720e1156e3fa95930ece102c711814d036a4cb419286a505de4c3a0bfc11104ca102c0bf876b0ffe577434d866f0f2a156c08d8117028e3b5c0db815b0c3a515429b93f729321b5a2adc11104ca1ffc3b5866f08161a6c75c95dd02fe05340da80e52b2210e49fb86d1261a12d49d486dd29c1099608884fb022e046c0bf81470ab606dc0bc82650ece1fd49e584a52c0e4cf43068aa58dba1f644f84265822228f427d811b022e051c0db8aa5023e047407d88210ed61ffc337831f0c3a127c13291ba954b192c326945484cb05e40b981f10d3a4cbc59580310c1a1b7413283bd154a28a2679cdbf08ea3762550cb630b5e2d72522c5b923710996132902f05d60ed41918321215a52d2510ce4129b63b7a0bfc61926962884522861902224d2c510817f0ece09f43b387090ab6438c2e9417f94424d2c30c817f148b13ac20591210fea3b5c6f795930a5a15442e895db261d05fe51081112696) (ReplayFast.packedGroup 6 0x212c1ed932b06e23822112c60b102d00ae3308224804b0f7c40e401d83be075432894bd1416190c4d985f5244657c44d0801d004a00ac206812f16622aa44dd440da97a282c32189b30bea488caf889b7003a00bc205840d21a214044d38613079a4cb44dd4651ac720072325c9390c4d190e00e94bd1416190c2fa963913ed190e0ea94bd1416190c59891330ca224e47e7864b1381194600e94bd141658e44f4464b805e007486880fb2686287a321d223005e194432586430816103432a8ac10a02184c4ea49ab87a626aa4eaca11143e2704a8f89d494bb0e1c8294a598bfa4a0251cc515146b0f3c99641139c92044c7a84a2587aa400250bc0eb056527a6017840d0c46189450b954325d9273e2fe95689373549c91249af904a41da4d5c3871d79269630685a2933b1eac6944769a99a092c12c8efc8ea30ff47528da704aa3c1a2fcc3fd04f9103e7fe89e904923652204d22520d64a7a00ec01d081240e45084409803a1024062840f297a282cb15899d0a2a00bc205840d2a8613ec50b80fb2605103e4f8801d081200bc205840f028e13ea207c5f9081e52f4505864b0c8626bc36994708bf300742048025231d1026206840909c1103e81c801da97a282c00e87510bf20fa49768a830c960094206802f081e03ec20584f70c1a184c08f94870ed217448b94769953e48f451a8a93153616bc99845f98bf2583a3a8c7511e5a52f4328864314e21c5a3a8c9a50dda00bc86b89a5003a00bc37687690ea252f450591bb15591da64168768934b1bb401789a5105a1db24d2c01d294d1d4652f8a8b0dea2a5200ec6510c86102c00e84092102488c38b89a5094226ac750821701463cb44dc87511e5526e60178f2e8ea3007401580f90ea22ab453289b701a238024d5c9a521023cac840802f1e5e26ac2058409134a12849119081005e1d44532829d1c02445427d49ab8ca2190c911871721023cb24d2d22321022694204840b093e09bc75086510c861c5c325801d00561b5405180f91c02273c14e8f2c934b194432192230e2e1ff40ef85a50c86488c32586d5003a00ac07c9223210252f450588250c4e24e47e58a25137626e44d2922513564a348c34a25a4464204a5e8a0b144a38040688ab3155a2ac42fe922503aa4a0453e8a39251a29ca512d223297a282c5328a6d14d217f4912928114ba296494681d5144926964d989bb134a26dc4d385fd0dea4912911d4bd14e1467e1fe8f02a1c70b2c1a6508183be52f45058a712be12b56017840b09f61024a51489180c62242017c02f149352f450549e99db20934783402f93d21864538802e93d327a4524908115aa1c6487189f695071864538919e94932a0ca4389c1210217f456a87190816103495e83d11326222c0e080fb09f2183450b8a491be12a0e38c9081150600bc56a89b30e7a269c1e785f51be24bb42058025003a10242d293fe950742042fe8ad5005e1c64205840d0a161cf453983cf101626444c989951176222c42583492446185427c80fb283e4cbc541541f8a162b54840802f0e7a29cc38c85fd079e202c4c9888b0692075491152eda83e142c2888a8aa5bb06040db51bb881610242818f2b1e2a118c78e5081805e420450f50e38bea217a684c3cb20d92b5696e802e95130f0cacc402fa35e00ba4f0c3c107e100be50894bd151200bc4f085a50e3210342048a0b0a2a137c3768acba1c6189a544c02f081a1024b14899c94670f446f845f98a1e140c55644f5a5da4baa017c6510c963fb430484f50c1a17e43a6963713c21c640178a0b0b4a077caf896330c4d00be50588330b4a28cc328864b0c8600bc012865507aa1ff438b828b076a0ffc16b83471a12090a519c64b0caa1f1c5198a498bea27da519c40b0c4624e47e78fcb14662b545598a490a123e82519cdf1257a28ca524cad515122acc5248acb1f8e14242b98fb694670f1451951338bfa17fc52449e1a26619443258643081600bc01284092376127c24e86d5014609c4598874d1fda183427a81a724d62782b1cc40d081203dc270563392723f2cb1956378816103430a812d09f158d67f981c0ac67270495e8a1eabe357c44db850b155958762058409094157c628495f09fa30dcc1db8fd11a4512fe25f8636a1470f240c5943e9663184c2058025081a00ac85184f6935f26bc4db8511152926be28a850f135d2c8e5988509164551c6205840928e24bbc231957d88e236f2a38c40b08123e04a5a8f9e89ab13541f7546b904251aa8fcc82129a9467e2fa92dd1505461e0ea89a09107220c31050818816103430991f8940751c41ff49e19382287c4f09523140529c641687fb0ffa1c2c0ef961d036e4c5c0ea90390c9600948c38ac507fe0f4c53890812c6a4674368957ca10320b43fd81df2c3a06dc7f6855d0c1a1732538cfed0bf2282c538919f22e529c64d78a5f151628d48408a70a30f20b43fd81df2c3a06dc3218025003a19548c391732c664f3405289f12c6b102c204849eac67190c32a918722e60c742058409072627c4368849cac631e347f5562f8e161fe2b16c8d9272558ae20684092c5303b4270562781da4f92b12c70b268d588e4169084ac4303b40db5491878a5242b0ec01d005640e4416924301f138ae1c38e2aa9230edca4894c0ac3720cc033428385ca0ddc3d78282864b))) (q (ReplayFast.packedGroup 6 0x3fea451c843040239cc1c848439086223e73989e49087080442183dd1ff5210e7fd8371077a0f7c1ed8a232726235c7e789bd14360d244e8466b87ea5302100ce7313ca29949fb94c7048e07c40f78a1313da028c368849b0932124c4cc8a0d1dce07bc1bd8381108619ac1008ea311463a7a335cf1711463c4a100c66b0086080444788951fba23b48a38ecb0a1a3c72421c1f103de3a2c76d8edf1dba210c2868e5913e606d480d4ee79dfe3c0474d8ed929d63c0a741d44507dd29969fb845d298e1ab473989e51426272c1dc8e832896281c2dc8a651dce1e8ca0189dd06f64b64a22c9810fd5500e3d181f103ea0d943e183bd1436567c6b94a65a7ee006c011845d014e052453281a1280651144de4a65804600b45325403830607c40fa81a106ce26f41de94031f8d512e9fb801b0046078405354458b16165c3e1932f14353b9e0f8836b1dcd3a0e509801b00461174053864d005a195c4ff944b03b6069c4de944513ba1f341bd87af03163a0aa25ca1313fe16c4747801b0046117405381490296193432286d30ba2281c794850313e613ec3b091f49dcf0cc44ee4e739ff60f6450d86571ff60f641e9864d0f9252eca5783d51ce60e344e18ee70f5a284a773c1f11dce087c4e84e738cae3fec1ec83d30c9a1f24a5d83d703e2512c198d4bd065e0cc4739432f86760cbc76c54bd9e1e0cbc73e544b8046512aa5dcffb07a6277297bc1f103de3abc97b8f10a95f3fec1eb89bd295e3fec1ec8a1aa95f3feca5e8ffb07a652ec4ee83bd13b21fbc0d794aea97718147fd83bd03e2263444281c101f60ef440583fb297554d65099225140d52f61ea89d0a9771c6408954af85ca396c4e554a78b9646b2a51c1ef1d5d523674d8d9d04963b62a43c3d71ff551d61b983f2a8e306d483f5455803600a492e948901f1511632681f10cae07d41b2836b07be1f1aa20d09106d550ce41987fc9c7338e41f94a578f864702511c3df07ba0f6c5358a2314ae041471854278dee1ff2830ce0120c1508e3df923ca7ff0f6c14582dd076a0bc417989bb01be03c401853fd840a09ca7f2c22920a5365616e8d9505ad357e9ff93fd07aa0ffc6af82b12919357e1ea8fe51abe1ffa9ffcfe707aa3f941458ff1056608349ff90a7024a0cdaa0fc095164d4ffe14582b307aa3fe433c94051ff63ff4868807b14494ff614583d5036a51141da47518ea24ff412b958aa7fb362412d8e9aa7c719648d7869709394f7e16e95b102414f4e30684471c0d3f8e0c583770f5e0f247f153cb8b5652ea9a0d341037d4ede38a93d0a75b0f0ca28946698ff0a4c63f53a783724d5a99cc79d284e5772997d4d109f6060c38c947ea65b21c40a0531d8bf646922a4c78d0a914c4e29981990b394c3e013802121a54c363df87b90cb14bb62ff94668aab293c30a84ff0a5a12bc27e8e0725da46bc2aa87fea5f705ec97d52ed895e13f470391af09bd4a5e38a93d2a4ff111c9be51df8b4e149431091df0a9126ee14589baa4cf0a2c80e89bb85ae3fe44dd82b2a49b0a2c06f8125256948f63078816a447182c40d91cf103939c63a2873f0cb10cbe199832f1dcd0cc673e83311ce1484687e910092f311a428b90ab12f1013605b804d0039473e34f87fd0dbe02ba8ddc66b0a7e4f2a8d7c6df0d4219628d2c5f30c4545ce3029172a347109407984e0a30f031437691f4a2e70f447e78fcb2686202c07d8719271d45be3039210a267184c25a873f09f9442e3e68d8f0f8d3f5e0288ec9087219ec3ff401d803a3f5a0b6c01d02d909e600e8278a1a70074b0349c7803a271a862c01d27f9294600e8a50a1770074b0650a7803a51d2838c01d20e1425600e94229ae300746b85081803a515283dc01d2be93d1e00e8f46a0ef0074af75023803a57ea810c01d2bc53ff600e90d29a0f00746834fed803a4f8a543c01d150d3e4e00e93b69e5b00749264efd803a4eb26f2c01d1bc938d600e95749c5b00748e74e1f803a510270bc01d252d385600e94ae9c2700747164e09803a50ca700c01d27bd365600e9338868700741a146fb803a1bea68bc01d274d1cc600e87309663007498e4ad5803a4c3a37cc01d0df12ace00e930c956300748104aad803a49fa54fc01d24cd00f600e803c953700748624a95803a42ea549c01d20f502be00e80ae8cb3007432c4031803a00c2545c469234a446a541c04b00ee123422d85a126b610d235dc6850cbe1aea53ed1a31cae029a539ce3506d208f2538c03922dd29b6031846f1c3d0fb684a83ec94d3396c46c4a6583a6069252fc0472121158e0db85630aca014433d84d90869292675b84d70ffd287e28a90789423007415b82b5016e408a505c45323d527de0fc82a293e3007406e953481cb007407290a693d32dbc5be838116d5275676495ff0ffd270668b8bda9377007433c9338936f006488549b38ef256f24d3c01d1d26341a265c9a7099638542618e12899713242658f88934f3eb470b84c51f2526861e18e8c8cab0e141f9465183d219ac021928a8c871eac944401d803a2922017c515262500767f686150c32007401781e488171454313402f8c8652f47f6860d0ca246bc017840b09f605240a381b70aba1fec3ff86550ece58742e84655803a20ca328cfed0ca252f430685cd15a91946a5e85d30c8745cc56a89f0881b) (q (ReplayFast.packedGroup 6 0x4e5aa5dc52b0b8a1672a5ac1f103de5232a57c207268d528e115812b05b5413e13d804904e9258603a80490cfa2582058c35f209d004e03280b10025521e17c935ea8f31df41b4545586364d7aa25c2f1258d2cfe0418b3ea223130ca958753222151162af88969be7012c24b8df2a84f15ac8ba540fa6b6262aa04c52d09fd500ea01847108d63ed2a01cfa709063e829fbc66f0cda1fda6fac31b1be9447601d911ca25300ec23d9128a7b7006400a81aaa79f1adc04485b71bb14c7e1ed931f05160b5c11a93fea7974f3c750526787b60a2c16b823524ce392c556526787b60a2c82a9266a6eb0e0426a4ac78e2a2b1c7fb44e78e12139a94dc3df253529d61e48a748c8717f4321533788ea52d21acc3af06b14c9e4109426a2df17148b753138c224c4a987c019261d29761e98a5ca23711a488d4e0987623822380c70127b50bee1dd82faa60b0ebca07432d87360cb2569c01f15a53cb63068f2ca6030f04a3c4cf59dde33d2528cefd14a1246e1db891aa0ef0f7c83b4cdd8cda337270bc64d1c2d48c606893009c6b0f7c71a52238c1e419c63f930ca3fb183c986881a9fcb183c773c3d9196938be17987849903144428a8c808f9f14ac2e3927e805317d45b980290f9e2dda65ac82519691f3e9ad87ce9c3b3fdc38a80f7277e2b1e89782ba805317d45b985f300522dd2537d23b20d6291a014c0290bae2df45278ac716fe36045bd8515247624e47e792ed1a462da45378b6c9b032084a444ac78b5e1eac5239239131e264c07d8105202224545b49005247610ec28a8e2f09f529be8e0874b18fe3802506ca8916cd27ce0c191ea89ab135431149dd9046488a4ccc029133126f61f183b4859f0b3c995465783e2528c774824d1e91073e32686450da9044e7ed92be819b0dcc17280cc80533fec0e7802903de0ef4089948707ee0f549188a0c8ca717f4922411393ba0f841ee81c7039627cc0e786530c9a1d344de865710661f240f88ee91cfe3d5c089833b14dd27ce014870b158d272e2fa88ed876e287a0e7c1cf07b23fea0e7c8ed13b900a67398028822307c401181ef29b100a64e58131003600a407c89f3022227743848e551ff606d432b83dd039e0e54982932713a933ee06c809493e704c47fd89bd23fa04c44de89f303c9286e1dc93ac93e704c400d8029139603e42578ffb0ca6193447681cf03961d3471185f093db0ee42f9961693bb26f49ab49d18a5650224e5c1310036008c08880a51ce626f409881e51ff6072c6bf49bd8262008c7fd89bd24ba33ec0db81d713960f6cafe81111b01272e4de882b291204c492e81d719f606dc7f283e913ba272c45195fd0262008c088919d1dcd272e32686570f92286c4f689cb13e6034470e49bd9fca3fec4e883e107b60f8c4ee83f311ae3f2c4de53298b924cda908c447242126f650d89bd13da4e5a4e8c1d7026257f4994882313a226f40828e48a6533fec1de8a0d941a286c4e894f1137919ae1db866aa5170c741c84fe583c62792773c395047d3b6e3598e8299f720aca2a4ac9a5da04147f94a07aaba4f9a4eeca1306f627724ffc3891fc927b650987ad13b927663d18e828403182c1004997904e4dd2451c60b19f5223e3d19100859f235c7e78fcb14d50806413863083eb143c79041e7859e078450382cf03a626f45098e73059e223c0fa820103e60e441a88ffb077a0d3c1ef83db13ca228c1b883ef11ae3f3c7e385ff0382019446f891511b222fc7e5878703ce27b44f9962102ca27644e5899714362744066830b2512202c3d287a9020e0b9c0fe81fb0e4a4a2a4f6c5f50c4628c42d285b913fe167c22389ec911f39cc4f2820103ea0e2416781e103a60dc43ce888f0772272a447c88f07de2ad646f8915142627e650389f9137a17fc5164a818b4a499253ac18b279529ae9a195bf2579210e8b988d683eb210c0fa4a2d8b6a4692447c3c3077e28b20fac88f022208041b88e73139626f44cc83b92656237c48a87fb03c2281c2ff8ffb0ffe29ac31191a50bea27e44f981f50e1220ca535ca07142607c40f785b90b6a27b44fc80a303ea09dc368883283eb0f7c0fa839094b71714aaf41f583ea07bc0be832694470b0476e48a3876e0ee452d484383a60b3e4cc81118402210c451888f0222272c5358a2306e2284c18e8a75059e235c7e58a81151b208c3fd4a8194361eb49cb89bc94eb194c3228a2d07864e4c46b87fb0ffe20ac411871722e62a02535c1d7144704c473981e511da0dc41f988d71f962774a9a8a1a8223284c42189dd0262228c7fd83bd03ea07bc193879d0f0e288c447820106e239cc00d8023005206dc06280f913021ebc3d68ab503ae23b40e583e1012a29ac5648a7528f21bb49e987fd014e04445464ab59ff6008c01686570052079450d88230c160f8c3fe9489025e136c54685f114cb4f4c29b49818fd226041f94a239146210c73985a51446299455a8ecb905646b255ac13111462a3473988431446299430485a50c9a07c400d8023005a195c0fa81ef0052499431883270f921fd40eb81b7034a03e42578e550be24ca455a4e59893e09c424e4a8d8c9a19140f8801b004607bc5464ab58b3e14da546c0a70da609da532c5a50262193432b81e5012a23b455a8a8d0f923fec0e393369447228c0fa81ef064e1e7445148ed87ca) (ReplayFast.packedGroup 6 0x1ff477781e11f1e141c4da48fd8b4a29ea446c8fd120617dc54089030bee27ec47e907507860fa4933888d142a547c304852b274a235cacc89d2950316944fd8a7b8b8a26b69118a149207100447e87ef080a101c83a8605035e22ac48189ad099a1bd4830898d257e235c4e98a1492d7012c9aa48fd94f626b450e88230ffa1bb450a840108061acc540848711fa25ac3af4a7b935a299c54e8a6710461ff4376915f14f62a341f48401080a2a6426684cf0bee031454781b727ca157c9458cd91ebd2a66484884b07e60dec54c49ad94ce0784282850d13594bae1f189dca4f310a498c5223878a28048bdc407080618043d595ab24b5299e0eb8a66a0eb075c4df442b888e4df4a5094d10a6214cc3b28a63128610ac32c4a67937e45ec9328a1d24ce41d44158a0f244641d441789e72a3e45cc46b8a8913a64a5c53349d387e60e141bd89cd13a62714adc89dea447488c4fa526783c2266a911d17b235a20bc911888d835e1fbc302888d131a2654830884b0bee285450089e713f6524454483f313b627341b89338911b0f4450a925b140117a60d78407080a17a444681bea44718148fec3d1239f46048ddc0fb235f070491c888b0f46264cab78447231b454caa15183896a387a8c0c447265d41d68bd91ac8aef062c2bb8923111a348a811c7af0792062c83a4921a0462484523517b8b4a17242e58a01142a27ec53a89df0c06101c201917b0aea40444c7915f148e28728bdc7a30f5628744119394a2bf0f7c4ee51578c2249422a5c54b0bae153a44ec1b5113a06028a4c2070d9a09f289fd3e502fa56741558320a22344449f282eb02fa445a888d3e505d60e24a478d99017244445588176a22f57743ce941aa2230bac1c4948f24e200c285dc2eb24f20c9c1c4917a87db0f143f7828107720fb2840c3db04520b6416783b306e2520283dc1ef0acd24d649a89e8a0ef12bc52792fb0be250245438c7f0a5e01ac37c95cf2aa6115e22b8030a0e31c2c41087fca0c3101420388a8a047175c2ea87ab0ae9408637e806aa0031e4c0f78a87294525b63ae896d25793ff61bd837717613fee5de837317bd261e03e89869fdb0f4c87492db04520ecc3d1952505b13f9625786152ba651f409688330ffa1fec387908b150e45f24e7c5f5139d3e4e38580d90ff93bee9ed911699c3507c6704d8d9df60cec743424b9b1a36d41258eb09b1b09241278d8c9e8f0f8c8004f2da9d21ffa77ec60923c53a5e0378e96801f003c9334cb5801e32d2773c00f1dcd3b760078fe49da3003c8fe4e73801e488a026c00f0099155600785549ce3003c8304e35801e46ba716c00f1ce1387e007930c9c03003c9f14de5801e473a4eec00f13b935c600793fe9423003c50840e5801e03924f8c00f13e1269e00789a69a2f003c9c0401d801e00720b6c00f02d909e60078278938f003c4e34a51801e2942683c00f217531ae00790709663003c6354ad5801e35c2567c00f21012ad60079492947f003c51f4ab3801e41ea558c00f1e8d2ab60079076953f003c8114a93801e4082543c00f1ff92a160078d069427003c7f649f9801e2a1a4f2c00f1f25270e0078f2c9287003c77e4731801e379237dc00f1c691be60078e2c8cb3003c70f4121801e048232bc00f1c01193600786fa8c8b003c68b451b801e1cc21fcc00f16610d3e0078ad483e7003c37c41f1801e2aca0f7c00f1561079e0078aac839f003c54f403d801e00f20d3c00f128504460078a92815f003c057406b801e1962018c00f0061008e03591488037457c3fd400f801e079c12381ef03e2006c011834f014a497c0e7882b034e079c1238111069e0e5c1fc81f31b3207921a7c34f001e069c0f382470c9a4cec0f98111072e0fe46cc81e1039e0dc401187ff2bba0c740db91910a360fcc06c8a848a370d3c00781a703ce091c088839703c2073c46f891513f20364567434f83c2079c12381ef03e2497c0d3811100460e5c8c8851b27ca069c1b8834f156a0fca28dc1e7034e091c088839707f207cc6cc43f9834e044428d434f834e04444f241a783e2079c0f7840f001e193412386450daa1d9c0f98a13069e0e140d389e4869f006c01181e7048e52d4052813103e207bc207864d0c8a1b5c24c845d001e1b543b287671d363c247818f0b22223bfa0d3c2b51ce5044600783f91ff500b67958ea1049a3b72007c00f1da2079c1238110801f079c123864d0c8a07c40f981ef001e00b40d38397072a195ca0a835123021b5c24d8493069e167a28dc1e7048e0e520d3d2f703cd00b64e18023005a069c0f382470c9a19140f8801b004607bc7748657282a39fc36b86d50926455c052806b02221d3c7938f1b02623cd428d8e0c9387079c97b800f03ce091c0f99182801f39940f381f103de505497b86571dd23abc123864d0c8a008c01686d722ae117424d84931e363d0479391bb00de1a544729093001e110c89f8e7f0ad646347ab4999876e585a0f3c1ef03e6270c0f38a1713313f661e78fd89de317ac2b34ed183e607bc1598e729d6b0a04a8a44f5a5d613d47da847d1bad3a6607691f49b230fd454447699b223bc475a824b1b71094e3b494cd1d32094c768425d826e0972a63c5cb0c61522e39c948a957b182455e52739f963f3c3029273037d53062d385d8a97b060cac65273a4e6)))) (q (q (ReplayFast.packedGroup 6 0x17cc4fd440393ea1fbc2fa8aa288031fdc55385fd080605944f3840122f613349ad81d3147603b41e2860d252e12bc8fa901b14c2155c2238f1f2b3113369ad89b5252e2a3a203c0ed278d101602a8eb724ea1ffa200c5fd0fde1004203840509b627d42fa861f127224ec4558905099a1bb43ff861d1aed136e26d89f4919737bc97384b703dd136e2fe87ef0bea142c6bd8a668807279c55387f711964d6cb1093bf078a06dc2fe87ef0802101c20289230c4618dc49d89451232212c20187ff0f0e151454e44038802100c26e84db1af2404c6ba48cb8fee0f1455388cb0bfa1fbc20384051362247c31b839f0bb126c63fb8aa7036e17f48028a370f261e6466c85f5155e29dc5558fe3076e3c6428a88e113621c640a389c291971fdc55385fd13ce232c7659005146e1e1c66c85f5155e29dc7f183b71a8e238446d8719108a1fb4356907499b31fdc55385fd19b23f8c50a4ecb8bfa1fbc0038401080e100c202891f150218dc6bc91211ae9232e4f381b70bfa1fbc00380f32c4203840f283f926b6232c491930b2b3633643d183711fc63b2c4ef49238be626d449193bf151f29841dc83c50bfa0fc446b88df1f96245440586270e321444ab28a8ea2f7100420385f32a2e469289dc45523d541d63b587f50edd4016295899b0f3a57740be93e522e2159a7efc7c502212afe76487fe94f33b5c2d147f7800e1fdc5044907876e1e3448383ee9487171c8804a37836e56143ff4a0f8f86267c9f047f7942a1fdc2f98a0f13f528be30793e107be1f0c6c782eb1d7a0dbc18e86a3059a3fdca098644941f1fdc2fa8a0f13e928ae3999422941f4d6c7ef49c58c1e14ac1f283f927ce07444d4c4f30b451fde7ef87f71dba28723fbc7f713cd267e27485a2933714ac3ce817d0b8e15923fbcfdf133628743fb8cd90bfe299c017899f1456290a4cfcc8f1042283a3fbc37106f60e144e289df0f860f7c55f89ff1d7a26fc3fb960093373f7c7f18a1d19b217fc4d483b7133628ac521802f133e28dc96c83ef145e295c3fb4a378802101c46c88df123224543138509146e4d6cb109299147528ae41090ff0ff61e8c3c389809337074c6478821141e00bc4cd49a99456074c9a289a9005e29e27f1c38113b53f7e2bb8a00957f0f943e194de957306844df4aa7800e2822551c407080a06bc2ff8636935b14cc0cc8173236d248e003891f157217dc553491f8be617d455148cb8802101cab08787157e17cc8f086228aef285446581d3000e28242bb85f313f617d44fa88cb1246276c2b5899b123e001c50489ad070228740178d81141d248e0038a0903aa44443ce89e703a6277cab0899b06f600bc50748cb9196001c50485770be627ec2fa89f5080626fc4908a1d104a248c4ed8ee782fa362eb1081e49247001c50485771196100c2f989fb0bea27d44908a1d104a279c1e18d81141e0e041db802f07de266c46f80ed122a48ec287884113dd232e0038a090aee17cc4fd85f513ea293c20084030ffa1fec84286fd0f26276c0358d8b137e248450e88cb0f5e277c73886a11f4a15647c348cb800e28242038403200a248c4658fe313be1f0473886a11f51362e2b58c8f143a26b448fc1d513cd15de0038a090806101c2bb87a3123d299e4df81d3133515de0038a090806101c2bb891fa00a404449e8d8a8aef001c50485fb0ad6247c50e8577142a1ebc4ef8a15104a279c0038a0919b2299c1b8838113f6276c17595948aef001c50485fb080e100c64789bf286a0f7c2bb89de923f247c50a4ecb85d6001c504836907ba26fc6bdc407080a06bc31b4cd9880e10143118cd912720e841cf88aa95772aec27f4cd9880e101426a83a7075218da55dc52f0cb12a76acc8a609533184c7734a819fae06dc02a861d087219dc3ff4a7b80ee46f42d0421f843e0d02533c5f30a72001c2008407080a46942e68939127624642a3854502ca1e1c0db87ff1d9235ec6bc88aa800f078c003491f923e0e9c8bd491f8fde101c20184050c021eac48f49cd88aa029a003c00713cd241e483854a890f5394369400794ce27bc0eb8007137d115e30394ba88630baca404007800e27d42188457104e0f0c38689cd2b32121c46b4457886212bc3048401080618c453d85f1281214bc2a8901b1caa3e1c07980e108ae07ca53dc43124ce04c40dc8a7b0c1218c42578a670802100c80985f1154a3bf47c385310e7a250c67686712806373a53dca67144f18242e7863093a712bc80c948b290a548447fd01b1d8e10da218c431141d121e8b98a1c8863001c4fa9267142a1acc1e184010806144c4e988dd11fe121c2db843126b627ea4e9d599252e273248bc0511fbd240e2b8939691fb1bb49ea488d895e18249b0812d271e381c3a4937b0b1e17c2003c88d141e001c7654431940216c450a4007800e10c450e47f787820f0c51344318c1612ec3fb8431104e338c0f081d724ba2a343fe855d0f2606dc1a787392bd643fc35290f48fef1fdc53385ce8fef001c2188a1d0bd3209c54687fd0cea1bdc70f90fe886322345074011886610c400a91bc801b19ec3fb4007a0ea18140d783c50fde16944468401080e101447e8903115641842f488d7122e26349cb89fb0a8e1694008800d000e26b450a856b1a8e1eb40b5913b0321240e25d8a67080217dc55d8a8f1056) (q (ReplayFast.packedGroup 6 0x57fa170c2e1180d0fb64598348836306c417383ec93f312bc84589f8a0c3508408842e185c241848bd81e4a3cb0ee42da85d8a2f71c243ff948923ea12bc30a8e552116417433d894313aa45ec8f247018e0201aa938c3b90bb1004e06880130ff941869388bd920c22bac95083c5128a212c9ead599171d49c6170906117b22bac93893738a162fca938d2712543273c5f952718e1624fc4a2886d109649c40628c0b1a8e2edc0a180871f2549c66058d4707e62edc1c294b316ed41861709061181941d61458634a0c34d140f250479d0200c24aec0f100611abe357872b12ba32ea0fec6f303fa0a8a7f2c1fb03fa20f26bbcd7718ad3c7e82388389c671ad492b94690fcd299e0c1891a85c30b8460349df8c2e4bec527940913bd26fe13f80fb0e3238ca170c1e517b20b844df8c0915d62e3c2f08fe517e522de2978a668bc30ee428a85f501a21bd4830939f0bc21344484884b116e3c7a830c3b912762514457884b1e3f333c1d29598937f2f6457582e118122e945c783c105020ee4acc88d911be22bc48a8ccf08162fcc2d286dd137e364a771c291159d33960af945c999f034437a82a4998f1dfc0af85368de30f8c14583b51dc64dcca3294050e222a149ef42e1980e1bc45478aeb198e07945ec83e127aa0a2c5f98c0d0bea585c42f83b70e3204b49b08bb705c201fc78f4cc783ca407c37849cb8e221bfc03546f1980e1bc45ec8aeb27aa30244198cb3210a272a659cd930b9a3d02378cbd915d607949ea8c09174a0f043788cb3176e302c1db838120c20fc2659c3e522220bac6c793dd1b2600bc1b8951327f2361c6fc46f1878253146598bb7076e0fc446e88df10da211c48a840b1b26302c3788bc9123641d4a714cb385f24a841b8839507e600bc46e8d9310da211caee93e50dda03143af81430d5a021ca0549cba52e272a64fc38904060bac9388d989397327c6728ccf198e32cc2fe89ca99cb33941db8c0d0bfa2afa672cceb19ca17d451a52a1a5422f229ffca631bf1418601788dd1b2621b4566907520c237e29eec38904060bac6c79271a9ba49c4a89828d02e600c2378c7a30fae4f749f346b18d621bc43af53e38e3a1bbc3ad53d5a52e3502950cc0b06f62edc99c8d93005d336e1ed92a0986f30dc66d939119d5286e3028a1aa31b54344c74cab8d6625b2654c1410ebe495c82386b31071329e9768fcf127217fc2fa9568993f0f148c649e78c2e50244f344099952329c6558c9f0bfa10229e3c82919c512b6256863a907b20f431d4d5b87c651aa681cd5b1a060ddc6754ccd8d6a0e0c3f64cb7999e33343d68cb6909b17fc42692eca76f1454a5653af82b63eba911d2230edd4e0637a9300a1031cf4840531988463952986c3c50786315a765c3c31d95004e3769300800f001c0094651800e19424a6c007129920e60038838906b001c41a48cf800e233a31dc0070c75251e0038946907b001c41e4837800e20da97bc3c3078230c2933c55109fd492e35987ea988330c462a8c5318ae3104391952ca45f49d480d5223958a0a2c8688a2504d21a741a6940c9fe73fcc9a151e18f0e4ada11dc6c504761aaa243c66d090d268e0f789a290d7041409f886910d63f3c482922f28cd46f62ef8546a36f0f748308d569c6738cc9f3518d8782333a8bdc5a101b145c614583e10e0e5014771851b28ca4f7a885d3ab28160e24a62507581f604a4091813f03de5072830cab127f23f8e25b95709eab034498049bf895e51c44df4f1fa8ca3f9c0d54f1985ca492a768c4210ba2268a648d405221531d6648930b18e9350628a850b1a813b2e1df8c389af71cf45124d798a2a30226bbcc311472314a6bac2031fe206d4501421587fa3d5410a8eae99b345c42b44abb8d321dba2aacabb0aa92afe1e28fc925012abe0ae8aae95730f0483c4aaf80fe06aa07ac70b0c2a3fdc9e384af09be422c33d905d01ea250c528843708924792555c37b07e52a9e107832295472a6c95a4a9d85d60e24a404a8f85164eda53bc1f904be1f4495b95c3060d299e0ba942a94c30ec49104a3b8a5e517250ec3df275d285639f8ed090cf14ac4334a0990421fea500c3df0f76207a4fdc531285927d638887fe93df12d42f849a9a7ce14ac30b89a91bf1279e216842f13bf38b455d917c93b712bc30693d3234617c408b811b0a6600c24e8c611095e4f4c2f891a30a6619624dfc4af2856108429784e12346247c32c844b21f926d607581b6857f18441fc81d0800f001c15f8a0893633fbc0664923940e37e22f6c5ed2751136e223880b10121c643d1918c88031a643fb86d4857f100415f84da880b101497e8abf036d247e07080f30061223e4078de48fef19bc335c66d0ffd15de22a937c899b12bc9e991a32a8601e40188e2d016e3b1a15fca1508021fdc80285770b4a276c26689bf03aa279c1e2866b137e17f440492250f46277c55c82be899b10042dc89ef0a5617f43f785a5035e0f449ad89f50bea41844c684cc8fef28542d78a008aef169450e8a150b7216bc4f78a010c1e3b7480289e713b63f8c1db8577137e17fc1e19341030627422bbca1d0c1e14ac2f885a5096e15dc22391568aef067c1fc81ef24f1136e4fd85b5142913364478808880315dc2008a00880740e40f244018fee2a9c20081d5137e1fbc201935b1546) (ReplayFast.packedGroup 6 0x4f348f483b50522400465941599882033c44d83d5036a078c1708aeb07fa05640bd87f5189621dc89788e1042608843cc8793055a301c2af8799225e57045ae8c57187218942728029096612c40f781110472103c84c90ad25ad0ab60d491e90f960ed4709829103de08e41988bc884430a241108f391c063a8ca0b829d18c5084e04a93e516ba0a2463a8d5282f7056406783fd1882226c1ea81b503c60b8457587ff18a60ab41098c6f02f6301c6a795c116ba31d42d286dd18ae30e4312870f0dfa108401485610a5a01ac11b840f21321a6496b4c758c4e315e49c82a7181905ee0da81e3180e353c0f18c0702f605d41fe87ff18a6084c1ea81b518ae169408586dd1082301cae087cb02f605d4376864718722cac49f83b30522211c8348e1303de1d6c992844b0df21c648cb4c5783c6301c5ae87ff07fa0f5431389391f9e3f2c62b85d10df2210486086470e2e1fdc64994ff047e1d44681802918e9324e2078a6b192531be2e6828904423c1479e8ea3282e0bfc63742ad819e226c1fe81590ffe314c0da81e327ca05cc0bc85cd05124acc1564c5387aa06d41458d5f05664e6c44e4159819e0ff4620889b036a0b840ac87f51ff24c5c629822904e609d484d90ad25b5314e0ac8aeb05c2033c0f181b511360f5462083fd0fea21dc7fc931718a634043c9879911c247a460383b51c260a4411681ef04e6026c65a4d0191c20a246808d53180d314e18b83b50f6e0a4462948e1a3ea23826a9d49b0811314e6838acf045a09cc13a80710d2e0b6a0acc0cf07fa310444d83d5036a078c1708aeb0ffe05649f2817502f635146748c53045209cc84d836525b60ecc17991d505b1314e6038c531a9f23844208d4e98a71ffc9f2817b19d21bb462985a50dba1ffc6a9870f084215848c2852d1c2608b4ad14d5396560a4437181ef0e2e1fdca184c538c4e24e474081ef0456528c6298719159535167fb828b11c22cacada920b20aa1fcc8ea92da9657301c189d5c1187224e47e58c552a6230320acc7ff019e0ff4620889b07aa06d40f182e115d60c4c44e8d010f96332c470901b0e1e10147d781591656384c543822d0d92561a680c2291a0209ec13987f700a6086a680d09b008e4ac41b24ccb8512173460387cb0c4e24e47e58c551e0a3cf479f8d0327221f546804c579e0a3a8c79e82ff186d315662b95cd18a92276145903b11390c4e06781e3051217343ff86ed07fa310444d83d5036a0b84575809502e605e41568313076a0a44869822b1a8a332c6a786f9013653da665c627127224fc62988471995351687494fb00e653da665c1a90f961d7c1988f711a01314e7e58fcf18a629ac6ac42ad819e0f54575942f1d021be486982ad29ed312e14589589883033caf3889b819e078c170889b07b20f4c1fd83f703521fec3e588771eae3c4473f90291e81226e0da80cf03c60b84575889b1996312c6a288410dba353c3138939127e3f3c42388b11881353e28a85111a65351644d81e3036a173414481e31896380c7948515026a314c6ac8d4f07a217cc9984d419f5e406a66cc02702b24382665caeb019e0b840f1889b1896233e4708c492b82233c61c4c49989217d46bb4cb58dba17447944c5182ea2a8c0f74c4b9aaa354c665951f18a130e695086250bea3512618d5c118a630c49228c5691c34edc6a08d52919f24e47e788b1a5da2e9244dc61319690b860ea80ce8513364c60340cf85c2033c41594890511134e362876e85132f6417080cf24ba20ac3fd87fd0e061bdc3048631119e226c0eb8aeb0512529c5f98c5d17cd0a26144930d0ff61e1c3fe87030dda1e8484584a917e630345c78bfd16ba2edc06887ef272617dc0d7860511b222c4454890509a5233e3ce8a8110fe173a44dc82b0c121ff437b873921fe2aec55a487f8f2a07c44a195db2ad6112488a807109ee06dc25b8ace8c773fdc07b871525fd033e5ec80cf05c24a5c0eb863b261a21fc9ea884316b921fe17080cf181a18ee257860910462a3493287fd211648ac38786fd00d6173c2248d968513302c1c08bb6819f302457582e117b2033c5f98c4b17e64bac0eb930d057a18242868c0d0fde30e46058b5d13fa06bc3028cd9176e0edc1c08d471fa64d0447088d711b2237407d810101fa060c38c871f0e363f2c45788bf114e211c9cb86b10f461e943d6863b128e233c5e4887f11364b2c0c8822716ee0b9c53b8289119933666058cd911ae3f3c7e59343257a4e5c07d87190f5a55ac27e84fb179212dc25a844b27bd336660593d507e63f9c1bd8bc898734bac606850d181630e45f3850d25d6075c98686b319b22ff45ae8bb70c0a25b41db83811a8e1c647e9934111ae237407d81831f96211c9cb8f4f0f461eb43768bc90ffe2adc8304cd98a72104c2db8a81195352547c44c39830a2f9c54085cf17fa16dcaac4185abba1e749f2817d0c5e3362067cc0917e62bac170940b05c22f645759403181a302c28687fd0dda1fec3c38c8f22be30e497b8ba513fa2f24082837b1c720fcc2ea88d711ba21ac7e7886d108e032406781bb030a32a261cc60918720dec1f988dd108e1d6c38c91ad102e16943d18980a8072baca01940ba816547c5d2540b83ae2d72a01c82318194f7e1758a9d159e07c4683941b036d4f76010845a955f2abc16b48b3a116))) (q (q (ReplayFast.packedGroup 6 0x14ac30c81e50c221da40e883af077a17c425b8cb508aa00c40f78162996b14ac30891570b4616943d195288ed30734295861903ca18449b0876914f23b5c3d191570b4a0c345ce41cdac2a0732649c0f107f131f65918f34965706641fc8181165531be1458cbe98af43f462b4c6381e2315602381b688b3116411986aa988f06040188b2b81be06da3b4ced718ad073662392270c3207943088a93186e0734631938525c21da45958c548ed300543b44c63872e2a4c98481e5186e18440e581c5025209043b486590a663b5c2d192e105e20d923b4ca93261209041cb80f1036e4674029928f0ed227a478841cd8c322a4c3088c4b270a4b840e68b2b8a6606645959312839b18645498c4b270a4b841c89309186e073462ac18118aa06dc38c80df1be20ef415f4c4b952642d49848611038a312c29985f11dae13b42d1859b015e1fd42e993d910651e162988784988f18640f286111526311c6318935072e186454981e518de31f44198f1098fb4e148a8870b18fa067c0e383b5153603c40db8c8980a60aea63ecd57076218d263ad1210bd931be30c81e50cb204a407881b7233a014c63788331c224b946dc4c6f8e160aea623c619152607943088c4718c714cc0cc85f118ae44842759313270a4b8262bd37d0b4616943d1959a988f18640f28a93216a4c2462383c518ae312c9c292e118c63124591874d2711318e0c08c55036e1c6406f8df100620fe42d2845529a1312e54990b5261219646258c49106602ba62bc61915264c242fe885f0c4a1c6449c8fcb1ae61e8c6259385072231540e6c01501e2081481781cd036d31560c081b701be00c41fc913a98972a4c30881c50cb2312441987fd0e221e842988a7898931c2c07882050575311e2fe8c47126a0fcc46b88df1f9624546b9938b0c4a1e8c2d28c7d025a4842623c28b197e311c1f08121249a0afa61bc28b07c22a4c61b83b522a2311e0cc936098834ad4018495d81be257261bc28b07b6415461b883318731fec3fe87110f4130de38596250ffe19f43d04c318e163fe2599cc190b6a3012458c5f311612cae89085a295ff18349be91030b312b265fd8c0517a22efc60c850b0b6a0dcc1db8d6095271fec3ff870b1065238676b958c919f17cc2fa8c46916317d469e489b966614245a2486b8f1a48943d683771f2917ae02982b8881319640cf833187f22a6c7f14303a10a32ca170c61919650ab62fe8c0c8443080c7f882bb0fea50ba0c9d6350baa21aa0bdc34d20aa146c16c415982f6033c0ac81e315d640e49b98c0682f7033c0ac882d0ff6078c0bd8193105a2b143c39249044238ac5db8b77171e08560fc821484430e4cb1185cd05123ca20c9c0cf02b220b43fd87fd044205ec56294552072492457f86f703c64f3415680b901f201141708193180d0b8641685cd0ba22b54368822d04ed064e41686f7032609dc1168ad5196505ee17080cf044203140f1817b15d50ab61fb838d22f105ee0bd8c068487195c9b14221836e033c0ac882d0ff6078c43b9249180e033c416903915d638347a091f301a22fca109c021002a06020c9c6d10dba3ca20acc0cf03c62bac0ac80671af23cd40acc0cf03c62bac0ac8d79180d056606781e3180e0b8406788252b820ff40ac81b715d6084c5ae819318ae189c2048c3883272bac17080cf04420ff40c987ff02b206dc412821304860fec15683030662189c204c5a51b261b74a1585eb20ed0cc649c8fcb18163034189d22517910c0eae08aeb18722bfc49c915106050ab60db82132b221e6c1d9831301e605b2121cd5f20e9084e062817b82f62d720c9caeb02b206dc067882505c257043fa819307fa1bb4062821316ba315c12141938c4e064c6c9424385c2056406783fd0fea08840db934906522d7457580c5104a1bb410995c107f6078c1568ccb032624e449f8fcf1f9621b409f80fb2182090c26e8ef120ed090e9a495eb0c8e1c5c12187f71925088606781e315d608840338d7904423cd2156c0f7055e0c4a110c0cf03c62bac6038d7905c2033c5758159055a078c4128c0704421ffcae083fb036e0314198804f0cfa086c07b82ab187224e449f8fcb10da04fc07d840915922e949058b2a881331249058c548663078c4128c0704421ffcae083fd036e03145ae8ac906622e9420486271872169436e80e101e622dc95c8030881324fc4368143010e09cc1168ab702210cc65ae85cd05123c1472f8ea30c4e0bf45d28939186e4a3467542ad95d6033c170815903c62094603822107fa0fecaee82890c4e24e47e78fcb055a0ecc181cfcb16ba302c606922524422f22156d0bd18aa2a4c45842218fea1bb41fe8825036e03140f195c1055a0884181935f032624fc423886d0286021c2fc86ad0ebe30220c9c627187216940c9430383c606dc41283fd0fea0ab4110959506524414192867902da1f2c37680c518622b2465b8f3284431bb406285cd0512189c49d88af06064d7c110430386520c940fb82a308110ab641287f507fa0fec0db81e301ee0abc46783b51a8a0bc459542218652397c7518f3d06062eda109cc3102f72b245d24159819e078c57581b51136056403387fd0ff619d443b817b18963d046598e0d02161b748f980d11082191c6448d430daa4aea0bdc0cf11360f540ac81e30ff61ff433a8aeb00ce) (ReplayFast.packedGroup 6 0x569c37c4d3d9286114c8f14d2d8d3250e2680c6a50d32129265bc4472941194e28a8652996b250c9b24c89950a39ca63cc5b509a9318e2fe93771a8d312e3e18922987314c461c4c378ce61b4a596c07921e92cae79a8e49026e36ba594c5a5088e532c59985ff078646ec9974b1f8a162132586c53114a110ae223860d08560fe40918c78941f18349f0873f0e8a04443ff89eb139527be295860d137b1ee43df89cb112327bc08887fe8ed32c345968a351651192e288864a8cfb12bc27b8ec71c59038e3b480e30061155e1db8ab884cb0a3c15b423f851626f20e3c557277d016630c81c700b20794307823e8497044451b405980b241c40e340598c3207940e3861904ca016412587bf0f7237e4094860f112206d44ae92c72b4e0ecc25a8e1f13961ffc33e82b49123016430c81c704ca092c3df87b91bf2048c0948c6b1626272c70f83318ffe19f415d424ba24237e4094860f27ce168c39f8745252e2a0428085310a6601ac58f8c4680b309940e38df90252016444b8923252e1634125937d0a662572125c1c712461f0c6fc80590b1a4df42998ceb036e092c0bc845d165509960e382650b16312c30c81e5038e09942c591c10c32174c8908a0f02ae0f940d08331298a4f9c0bc804700a601541c884a10fee09cc84c426584ca111c22e8a0f02ae016444b81c70c3230dc3e181e504970a641f2901f066253140bc804700a601541c882331dda3ac47ad8f631b6a092c4484c3784ca283c0ab81c70c3207948808531088e0f9419893e702f238b43fb8cb684cb283c02c8897038e186461b8c4b0f721efc32681e502ae0f941328c890661312e41090fe986f297c0ab861903ca0f9480f81a10662531461b803302f2014c02a8597072208cc7768f5b1ec636d434a824b215130de9f381a10a024a5c595c39104662c8c7b34a0f8c32283a58acb231f61283e69e81b6940f17fc9b349c588f23c5202cc61903ca071c3078059047f14ac2f88acd07ca0cc425a84b702ea271451b87991c3d016630c805903c9049e3078a0e80b301640e381270b4a281c6fc938504ca2cac119839118c608fa503c1c519d603c40db8053140e1ee43df8c36824f071c8389297024e04f628a850b17ed049e02c81c7027a37e49c28265165608cc1c88c63024d04f6313893f10da4a5c54081c700b22c4c307861901f604a40e28b15018a03c44ae813d19d614cc0438a79062a1fdc70f4b158c4e251442581c700b2312c11983f31629312e0db81c507ca183c9f087c31a021d1453c83310a62014c61bc9cb05752c560e381c50c4e24f494b8a811626183c30c823307222c549f38a790e8a14c4665806b1ece2c7e63187f706292c5642287a30f721efc4e587ff0f0e1fa45ef4b138dfe42d43ff40598c3201640f2450194261d143ff89cb111e27ea204c60f23d614043dc87bf096a272c6834059838e0f944d6929715020cc4078820d02f2318c02c433188121cc2119c33104651aee28a8d4c866334b419843ef92aa1aea198cbcf07022eba119cd2d1781071e11981c715e508ce30c81e50c322a4c1988acd0a5635041e28233038e18442f884b5096e04441fc8453196a17d45734331838e225c30c81e51a82071c1198b2f27162514425959b0f4618645498331261230dc1f78b13270a06846258129072e34fa589cb1f1a8e2c4a1f7c3c51a5a1eb41f783b716290cc66a081c704662cbcacd8619135a350c570938507ba196409480f10661350e3d68af09a83071c57146eb8dd601aa69ec26503c9225e44b8ae89a5b3ff47fd4d2b87664eca66fc2eb06dd1da63b48030912f16d457842338c32079411993bf0c22155e07b84af039908ce30c89d103c9084638a8ff7112e0ae20e6c4e10aae138a0e3c61903ca07344d686110422071c66f81b501be03c401886590e6211549c283af07622a4c3ca879b1a0608cc10193490ffa20cc4a184fa9a07174c98d859b1ffe465a119c321072a026c042823313960ad266fccdf036d33d6996862699bf071c108861903ca07344d681790e620ec44d68a93112e0aca649d2fd19e9316697793372afa3e020e3c1cd0c3207944d68265033e071c1984ac9833e0fe454d80c2866306dc0bc8a9315360c5c1da426581be324a108d005039b4a5c0e6861903ca0cc41328211224207943088a8115262b242d192e10f7a4e141ee87a118961fdc62c831495932a4c2f785310a661e843fb8aa5062a318c32c4211839a18640f2826506624d84549930904224e141ee812919d6312c0788397048206dc1b280532a75084630c8a932612184497093130b3a167c29884550f42272c6238211248d099619893610c2206e456485a50b8e337c3138945109637bc25a861915260444229931b0f8a09948074ac98a56455c93f84551bde12dc0f78562866306840e28331159a06e4564900e8663067c0cc83309a0314cc53c4ceb8cb214cc76b937c99bf14442858d2c999714cc96e4cb79f5e011c25145eb8bd606da132c265183228f45df48718c4e21c40a141cd8c32079430881cd01ee4efc25795a726b635023b4ca9b1bd507363b485f5039a2b34295861903ca18442f884b7096a0fe4549811108a6455c2d185a50b8e1e8c5ea83c51ae6264c4ca89151096189c2888d2b147a337a3b4c1cd159a18640f28769033210223b4c1cd159a)) (q (ReplayFast.packedGroup 6 0x37dca9b931a817700cc05690eb00661b6402c83fd0c1a2c3401986d91e5601641fe8f0315820fec52580bb1afe06d430c86d916e23ca431385d3154a24e48028a37096a3f3c3fa87930ab218d43cc811113862a54229869f242a42d462c8183190a577c60e40bb9afe355c9c2823d1a362dc479486270b1215fc49c8fcb0176014462c8c83190a48946394b0d964632047f18e069583096c6d14a4b904a01624e6c0770c1a273483485311a0502a6102950a806702a401980711aaa54846508583a16643640978ff1017e37bc62345778f8a0daa251c711220500ce054803300b23e54416852b07f6075430684a30b8e3fec223859924fe0d74a8383b48947183429581ff0b06455c53c42f5a20a0bd498d4033a52e00cc054805907f63e5425181d52a4232842bb8a4b161a1b248819055217a2c4c5604b0d9fa64eac6234a4b8fee44ea2bbcca12a4201e4a8390d91fe2311a251c033015201641fd8f9512c63554155820304e601ec86142ab888e18346508eb1036e436403d8fd304e61b2436782ab1c220ed41c785a283ff183488281ff00f601e47e990612c3e30da0ffd105197a43d43519060806702a47ca80590c32174c019914903fe128c2bb81d50c1a33ec8f485ef0a6232d46654577840a17e48f486c71619128e03c81c5210e552c058876704f507fe02c80330c32174c05483fb1f2a258c0ea9149194233ec0ff8e111ce61b1c7e9908683ff18342ce8577071e555a019c6190ba602a47ca80590ad62c8c251832b0b0639dc01985d30946075465081ff04424b720ffd0d91dda01ec3e28c36831f18349f087c32ab900ce123829900660814a9085f904e63a840dc869d0da6196c0c781fe8b0701e40e28d79025e36d405f8a4b20c25502251d10512c6167c17ad0d504f61a6461b40a980b220b417a84a30152160c04d80a1200231422c1c2f5094602a42958f9518b640a456680a7045e01dc1b587c30f8a160c85450298a562b344e64c5b9ac2297c0db42f580b220b425180a905ea171c2958c5b040a0114025804720520aea17ac0591f2a02a417a84a2a247448c75b87fea0d301cc03b925098b74244053807721690bd629582f5008a273403991bb014d314662881b685eb0fec4d9807708a6111c83482f48947128c6bf8d61200208bc62d51e98c1a4df42ce84530f7a29428abc7bd0f8a272c61b87ff22ba0a3c08844a3815201647ca91570b8e47a436884a2a3d3171c8ddc447136546165a793971759455e02c882d015201641fd8f95220a42d4882852b22ae461205dc611017617c28c2c60d09f641849908e24a2af183c9fd827b29ca30da2c2c0170b0a4432881c3b3051e0da43de806a8947128c2fc50c38bf209cc364902e8b0b430c15f40a98c3202a48818584a277081c2fc5105a02e292a881d3d30ba5162e247858a8b0b1614875c82d00b1162e248960a8b0b02a430c85d30b161614800822f0346026c22780848b0b02a430c858521c3448485a45858b1602a47ca858500b13f5e27d8fd718461a5c25050c3a98a4ff22c2c5890afe161430c85d307f60754861849b013640b41da82ab29e613ea861c8251fae128436490a9984613ea2c5c0a900b218642e98d7f0922026c05090a90b16049e30684fb09f243f42d181270f8a308a2c5c58b033636d452e8c46a15302a430c85d31afe124485490b58c1a13ec87e91370b4542a605486190ba601646bf809b03aa40ac0db40a980b220b40545075889e08bc042500192ba06d47d8c19b2895397e1028fb121d60aea65ed02f186d292e65e8c36815318344d98447038e02a24d9c60d09f613e48a984b5200102a6525805907f63e54229845520ea388c6f382f5044202a43fa89cb0f7a38ba054c2bb0ffe081c05489b30f410bd622a8453202e397c30684fd096e337436989c304ea3ec4aaa82f50061397e22a8e5ea0eb11542298a4b00b241a67b18de71cbd3d8e36f88250e99397e7b182ba94973e5452592112b8e526482b912504e5292e7ca8b231e52397c27d8453149630de13d8c3704e5397e3068f9520c2397c27c94d120ae454a72fcf9520c22c8c7948a4b9496397ca6581051c7d418613d82730ce63592814c7f50acd284654d8a10a0031a7c8614fff8b3e14c48634ffb99a649fa76fcda51e0a093c76f4ee99e523c5423d8da2938b2714795424d9dd23d241268eae9deb1274252804b2acd09267508ffb04ae092477a4ffb9ed209347754fe39bee346a7e9c07b00e209ea05dc61103a2067c05382bf017635fa7d8c20504e9128e13d860d088e4f4c25191250a56494482b91009f2b0ff402c4f6787f60ed27b1c205014d3d6e5b2884d17593bc60448da2847b405c9619269047a4b24a6948838bfe220c9764e5f974616cc5cf44b9851e00c425c8e5e98474c843a64c21969e28d45b04c1b9846306c51a8c209ddb436403c84550b3d3b3e1598e811d9d3ac6650952103013a0615b8679056535663068d59076939ceaf283b49cbf00c44ae80c2939b49fc4e6937c9c2314c4af290c49b6b066c54d80b09af303c4a908d7e9aef0acc6b0c1a3033625726acd5e50b32167422a902c9aab075402c4c8d8a2a142c6464d53aa324e126a7c48508f236f26a6c5010ff61ff4a1186ff03e1351684193790f7238b26a1c5091469350624e804b0949338e3078ce29a7f) (ReplayFast.packedGroup 6 0x510215bc7bd2b790aae06b80590716081410382ab03fe18343a686df0dca0a3c15b84f908aa463a155c60d27c23a4c7164205871609d410287c50e263f843354205a42a35dc1b541ff80b2035c0ff82ab04090bde15982bb0766440c3fa89cb06c61e12155c231104a1c1a102c0d703fe08c464380d703fe08bc118805907160f4c2fc8207040a36d48818c85076a01ac17884b883ff016406b838b04e609ec1038205055607fa132c2f70f7a01ac4e5826485ef56f490a8c3685570e2c13d86c904e6081c223860d271243f4611880f1d262a7a0ffc05907a61c4c1b3921506d60bc46b081a31881035e6aa805901ae32840ff807b20b2552c86c8c8d205e3fc432482f707f655520ffcd5501ae07fc03890b321b23fc41558cd30f9e3284a908c468557016406b8d55216601c486c8ff1191a04bc05f954b0c1a328407d80330556193487a86491b2e1c6417b8def2aaa2cbc59b83bd1be24cc457d42ab825e02fc229889c83ff3e541398203055607fa44ec60d2a9630ac4e542ab9aaa035c07d8f950066334c3e78b2f112e0aac1de933115ad0aae66987cf05551936aa58f6321e907fe6aa80d71f2a07fa06bc64d113a405c06b84fa913b19346408f951aaa01641fd8447013626cc05d849b205640b444e8274997b410c9ce82b4990f1fdc3694c818c9a355464095d5216932063268f9508aa114c05380f11cbd2cd69c486a30e0f111c306938921fa308a326c64d00b218641fd8707088e18349c490fd13661a8c61185c727f6438244ecfbf036d1c1e02c83fb1f2a09cc10182070c9a09ec3648e110c1a4e244128c228db736b47918ee51e1a398485c8f528c9b3e5402c860d07f6193480b90fd09f64c8471293fb18b119368308cbc838f2d1c2848b34806701640e3803307aa2b1432686db051622743838393069a01640e38d7b0db51c1e383851b2445227682a94050725193602c8033038e2b141ea86db1af64e1c1458261045641149a3895d2ac6193236dc0590066071c562828b19021b6c9df80f71d9d1b6e64080590066071c56283d5051657a436d93bf20761be236dc38d051657a436d83d521a2429444e86a304c2558c643806a996b0a2c64283d5076a0d3465a8a251d022a1a65ac0f112ba4254178839295870a2c1ea8e73025a0ed476b8ac2990732d43fe42f59c8204dc6d241c785ea016464181d52a66071a641c033190603dcab94ccb8b4a37c217ac1c700b200cc9e68c8305ea075466987cf277e03dc758838d22323fc217acc830e1a071c64184af0c1a016401993cd0c32258c8248d5519da0bd49df838d1d61071e64193d30c1a071a65ed10509f532de1c691191ae90d2e3de87c506950c6630683191bee3a4265ac01b1395323684390d90565321e1479446942b0f6450a4c8587a64152641c05924923206019813d1e690926591824898e708f483e8e2484931b6412444ed8c1a13b469f4c598c1e203c2d149bb87aa434485289bb046a4002629d0a5046a35c22bbc2370aed2aa62fa8aa8913b429495780e28f934e140d082d506d500ce5258059006618641aecd5507fa357c1ea828b18a6111c1da889d0a56171c3e7910106ba1f2244ec3d505160ed444e81b701e23164561c60d07aa0a2c73985f1158604ac27686f918e62892561c60d21a242943a48ac322ee168a629c3fd18a531ceab18c8098a70f5414583b5249a357c3068c730a5637bc56684b518a604ac76b86f909da07bcab18a25190236d4a254c81a05a425c2d14c53a49a4344852874902221ffc51b8c53045607ba639c3d505160ed444e85d3036e03c43e48c5985e21be44ae823521491f263068d591ce61e043c887c908a6166a628cc5918a10d2e1a590c498db4c2436a4c1da9ca3072634c5f50be634ea62dcc19175628d460a4c598b6a532c4268ba298a3532c4268baa986f272c15b4ac9a92e2df23eccd5703320afc25b8ac88ea30ff46fb87d9206e1d4260ec6d5183719b46c14b178d323a544fa86d49583467443183288aff183c9f041278ce2426205dc447024d00ce02c882d158215fc02c80bb00662c5c539c07107f60ff48d88b0d10c6253c24d82b3081e0ecc5394b1780b200cc05d857f15822c5c285851527a62fda58bc3fd162e01c41fe8863161a126c9e54b17888e26cc24d93cb10c601cc093c12721692b0602c857f00662b0403880a503aa5482586c07107f6111c4a791b110c632dc2cf934d05752b0602c882d0176111c9e98033136632342d2862712723f2c5258b0c8aff0164416857e929f071461b475187fa12844a787508aff2b042bf805907fa02ec2238033252e04f458b87d9094212949a593ca958301644168a4b0afe01641fd83fd017600cc94b8c8d0c1a307456080fb088e30dc3e78a81190e128460d87f706d61f1436a4c1d888e07146288c59183a127a62cc4950ce2426465b4c51894a30762d28c1c96e314c41d1457f817601646bf8a4b105a111c87e93d30c1a26cc2e38fd68177183402c882d0176071c59140bb806602ec2bf8059105a292c1fe8b709837306c4268a0718da0f2c6344b71815a18345608b1716e130dea9089632a0e01e485e954b21b249622bfc059149600cc05d80ad105a183430c83fd038a15fc5b8cb71183b189c49c8fcb161b2dec5b48a5916fd2b066fb80b300f643d22bfcb170ab3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1834a7287f706364ea48c193e686371cfc8d48d06863318644198df9005a183411e844700a64bc4a62819f072a13ec27c91330e8a12dc14b8d07212a4fa48d4835d04ed014e30c81e5072208cc11e802d00a603ec18c831b088e07140e587cf15020d34250876707ed0d36306835d222a19640db95a7096a336218dc4470c1a1ce4a6293e71f8a387c32d86cb0ed6337433c945f081e3c1c7808f031ede3c2a18cc053072208f430c802d10664bc4a62860d038a1f3c540831929ca1fdc36a804f04e6126c1ae8cea863304a418c82f7888e1282029c23d088e183430c80531bf220cc27d90fd0ec60d342d14053847a111c30c860d005a066402984fb09f21d8c39784b70635014e0cf81990722111c22e860d0ad620cc97894c505ee53943fb86d5009e09cc24d89b2809f086c029804e85ef0e4417b83198d020d748b3827519d21ffa17bc3910466346c71e8f071e02367476c8069087e25bc47d88f91e1621644ab913721623c3c6ff9335036a25048bc86da847b18640f282f70c320c6411e882101b20ffc0948a7c87ff40142e9835d139a029a1aec04518a908f618c82f706ba08f43b3882107ef18343ff87f7069617bc2758d2d0b450d2e3068def246908f61ae81290632183430c834b047a435498d435d86320bdc30686191bf207441d8835d0eca1d9ca4187ff284a114ca1c81110ba617b21aec31905ee183430c834b09f64c6c3b1834da1be1ffa1a5d01708aa08f218cc963033e0bdc18c80d9014e297c72b431985ee067c0cc860d005a0c6411e87650ece13f425b84b506370a5c3ff915122550c6680b902f0e6a13ea11ec391055608f40568a5285ef18640f28b230c3220cc97882f72a7a0aac80285d3124644dc2c694a085ef2c8c30c89631066183415590050ba626cc2c785970be213a49f342ab84660e447814253a9ca321a126d0e51c6908f613a8b4104f500b602c802d047a09341ea828b20aa26ec1ff93cd024a04ac65a424d80b200b411e83d507fe09348e28059005a08f480c83d507fe0e4c6378ac2849b08f4016805905160f548688749190509260d087c3135108f602c802d0c32292c1ae40bfa02e02fc9be42198ba63d02016c059249200b2103c71927110816a828ac0825f174c306912121ea550c9c480790bde29e206bcdf1257a0f3c57a40a99ee23ee201ec04901ae0f441e68b1080670964757402d80b200f4016823d07a604bc1ff8059007a00b411e83d30c1a37dc09791e706a60d1c2d1946f03aa31cc1a69059232d00b6097803d00b21834103936b005a14ac84287fd0ff65694088845300664e6c20782490802290a019c7fd0e221fec842852b07ee0e4c1a585990b4615746b081b6805b04bc103803d00b200b41ff83b10ffa1fec4ac8711056206d42078a0318d900b602c803d025e0fdc1028033112e4dac10382ab1e82094c24d802d1c560864126402da6d62cbc44b839301520bdc0164253807a04bc019889726d63d0402c8205165e18641298f3501521fec9fb8e2b18d9094e9b58253224a0c5217bd3ef06361fe2102c60d20fa081440e42ab8c32174c58a4205872654e450a404f809e06da054c89b038e4c2c0548509163104be01e80590c3204bc102852b07f60aacad28e2505ee1f3c2e3903122010bde3068df709f6253c2ac42ab847a18346fb93e10d46515c62c4205825e01641fe803d00661834102935b05560c6468d840f015a0bdc431431987f61b6422387cf0b8e253c4d942ab96062bf45808b0504c717d46a142058c1a01641fd83fd04c60aac68d80ad040a0bde2e390688557183436c94e50daa171c60d84270cde09960da856884c700cc56c420590c6464460e840e825f081401e844704c6099403a8241014a1a8c00b84fb12fa0c64097426584c6292c102820700b20fec01e8b35129e1d42131ca4b040e081402c83fb07fa00f413282ab093629cc13142ab80b200f41fe83fb040a081c5258265161a46ec1024265888e183468d8d5d2a8213ec2f7894f162e29e2131c0bb1bd2103a103c033007a2b62102c033112e186402c83fd007a1b6405685d31a0a2b620ffc7232b65035e503804881532c745a3930b168900f60548059007a4f340ea8cd301ae1f3c9ad8c7c81af02a402c803d279a07546698cb70c1a30e458987fb14f24c2405740bfa02e580a054c03d015202fc223860d01ae14ac2e385992b4a2b546f2956a81af016401e8cb701521fec9848706817f016430683d9103620743df873f156902a601e936b164600f479a404995ee2bd451a8afa807b4a5c02c8d5501ae0f4c1c58049007a02a46509521017e01c42c140bf856e09cc13d820704061b2403584b51bde2c4a01ecd550092016406b83d3007a02a6118807b20b2552c82a89ca807b012402c80d707160f4c6aa803d00e242cc05490d91d021f14132403d96463554024952101f6016406b838b006609cc13d82070e260dac0c1803d017e37bc59795a915ad012602c80d707160f4c0ff80490142026c80082050462098c15982bb1b6a128a102c38b07a6026c80080a1056e081410382650f8a0d9c90a82f11881081613a82bb0d92272a054d21506d602a4848404983fe016406b838b07a60124118822f04c608146f382f6840b379c38882ba809307fc02c80d707160f4c102820700920adc4e182ab0f8a) (q (ReplayFast.packedGroup 6 0x2d3a2acc179173914060f78a36882f282c4e54415882e105441e44098e6a0d3656a81110ec61ffa125d5a509f6232c229824a84a7250c4e141b39f6203920bcc1b307820274029825302f217d42f98bf917e240145d98331147905e604e81b300a6094c2c183c10bfe189449c8fcf037e060c4a2884b0b1a3f2ca2c80fb109a0d3420481790a0215645c14583876e4be22acc70b0c322efc42f921d0c1a1c643d18a0b0bda4e2471188910ba514061e085ff0c4a24e47e781bf03062514425858d28b203ec30c82eb0a022e545cb860d0caa217c90e8c5716ce1c643d18447071217b4aca85d28a030f042ff862512723f3c0df8183128a212ca2c80fb0c32016438594b70a02156432a83f318320dc43068a9301d63e4c9398c5705761aa44b04559878217fc31289391f9e06fc0c1945901f618643068b7f1592315c8908f288a031c2c175937104060e241d8828f24660da43e281f082f305e45e84409813a18644198f34869b0caca3a834d0a0248942048bbe8a0330640bcc85f0e3205e2204c58d244a19545798b9716fe1c2c07594b2869b2aac62d425396b22d945b185f50bfa217c90e8a3518c61eb431287190f462d845a88b53128a212c2c68655169a2d2c385838926e21db43b5921504d603620d9c09d00a615ac61f8bd517c22d5430685f50fde0f3c8369189035e18945038719127224ec07d810927123f3c71193a9037e4e9425488a90eea05542d2861917be174c1ff8539032222040d9417981f613ec80b8a231e5d02760bc8ba102f2094c04e83c317f20cc451e865507e62ecc5b98371069a16345c5434d80b203ac1108d4c866317fc46b88df1f9e24540df8627145a060c2dc8bf10f9e2f8a0bcc331013a094c1e185ff0bea189449c8fcf037e2514425945915122e0402c81830bea18944a2884b01f62eac51e8b9901d605e2198c2f7013a094c2ff85f50c4a2514425858d078624e47e781bf03060cc45ca8a3d07e62e0c1b8837b143a2e12198c5f528b20f0c2ff862512723f3c0df818301f6183c30c8059069a41f49f087c3141e1d1405d931b0ba61154274859d2b4e14c40f38a9f13960cc21a6c0590c4a251442580eb02f20c5611983f282f314040bc425380a62d640298253169d0aae4a2884b0b19094e04e805304a60aac17bc739264e208430782f724790aae30782ab27c21c645a68b610b1a50a425a42ab878217d45a98b4d07720a042c68ab911b2237c2f185e5122a216c31382e516a24014a654253813a183c029907104a64f843e18a0f2996189c49f8945108e212c38c83c116c22d8c32a8a3d0eb60fcc5a58b510dda0dc41018a132465094e3078b6304a6237c48a86270b4a16e4a658b570a5626f4880425396a62aac5b140d590ba035204ec0530c3207945ce809d297e2f74129805305562d52129c053013a2d541e6860f27c21d141ef94bf0f8641f430c8a0f1a1e489c5038e8d01f6060c05d931b0ba61154274859d2b4e14c40f389cb1502094c2658fab1a26156468a409d8c1e027439c8821264e43fc17bd42315690276029809d16aa2f74155c5ff079a2f545c385f5273e1bd4503893f01f6211c25a875f0e324e245e986b317bd0276029809d0bea2f5204ec09d0a020aaa04ecb55079a17fc31289391f9e06fc49e8845140e03ec0c1860f0c322f045ef80eb036e05e41198391013a207c8f583b1088e4a445e985b905ed027604e89ef244d05e60db840902f205cc22a8aa318d50bde22a901703de448468f409d8f461efc3dc87e91396518a029c31500a6027430881d3005a2eb417b81a1270a048c0948585198a17e218ac1d3005a014c04e86110c320c5417b83dd03424e140918129069a09242c285832c2a17f43128945109616345ca8c63170519365788ae109462b6a18ac1d3005a014c04e8b970b1a2fec46e886d062a2bca324c3911ed9014e0e983e50c2218640168052813b02745ce45858a5607bcad28a791fbe28da25fc5310bde148caa084530af60d3c6be8f89097e3eb22c1cd9918d6036475d87fc849320cc3fe87fb0cea1c5c32786e32b4a474a04ec249013a2f545f08b870bea17f4312893f10da074c571831585ee03446a94249813a016408e938517aa2f842fa83cf041b0fdc8c4409d813a2e72029cc8f00a606849f087c304924e14491873f05362a041a6831520aa1fdc556409da68a18445ea8bdd013a2e1c37a81d3191e014c9f082490e32489c565409d87ca184402c8583023a37e49c287d927f62f04106823307220274a1e8b6e813b02742c2420d8b060f9408e87d9041a0acc15d828f0e22351470f87f527ce27ec71645f994822e022c6c3c12b31160e1f280e701b6051c15f45598d66342a25cc20b064d12d637a875a89470dec91283f508570ee44bd440f822e046c5674401888e047421594831a810ffe2fe89b887ef2f043d68bde863724ec97a893e832b08cc0ca4319972a48945c242f780a63cd211ec3b915b508161bd8b9a833f0d749aa40538c320794029802d033e048c094820501b244546354205833e014c11e861910664bc4223860d005a266ca08834d15020bdca7287f706363f14035419f80a608f4223819f09f61cd43b1872f1a0d067e029823d088e1864306802d10664bc46fc899b1502067c1fb831909f613e42508a13096e081405090d287ef) (ReplayFast.packedGroup 6 0x3ca20bcc7192751035e5f78413180901264b78053009220b40bc81e701ae169430d831707af169459991fd29950c5e29587fd22021bdc6f284d3015d035e0f381790a16111c306896f0bea0664a67862312723f2c18b80d7071e1c6457a93892a8643d418685ef00f2238218bc96f02f2142c579819983be014a0bcc04900a602764168f34809302744b581990bfa0274016844712de17d43128939071e0f5c0f38049062e1ff43fd8c510c8e05e21ebc447033217d42fe862512720e3c04e802d00a6079c18b85a5299614ac3e790051bde569488084b7052e1e447b343178bea111c0cc85fd0c4a24e41c7896f013a01240168317063630d21c7cfcb1f9e183451495df071e4e5a18dc5f50bfa189430683d7063630921ebc5fd0c4a24e47e7860d145234a4aef838f8bde52f201ec5fd0c4a24e47e5804901ae34a438c87a300790c5e2fa8199013a111c4b783cf146a0c3483687a30e3200f44268b60807b17f431289391f9e00f402480fb13e6577a0e3c5f5109a12d20ccc96f013a066428581c683330274016896f0bea014c2ac85a515e62ccc7ad852b22021f3c1eb8199034237bcad284b7052e0fe41da842924f20e3c18b85608ab3027401684470c1a25bc2fa86270ab22c4466b8c9b06371bd4068831b159515664b7809d03ce189c01684470c1a17d425a888315e512d649f884715f6318461684b50dea034418dc7190635079e0ea8052813b25bc02981d9013a266c28485590b4a16640f3499b8bfa07642fa862512721844610459981f616641e783d1186916662d285988ab314242fe81d90bea188c49c861116c10276029896f0ab217d404e85a51666079c29595a5029244046808ad4813b2eb40ec8b65079a02722acc96f0ab2142460b455980a60764223896f0bea15643e785c7030626cc07d95a916c915664b78bad12de014c0ec85f516662d941e6855892fb0a8c32884ce92f729145f685b517c925be76e805292d714242858aee92c32e8c2da8baa929f01548914935813641d2491c52b1871226e7fe8bc08d771aec44d423b88a208ea197c7a3065d1b8e2fd86e28ac717bc2b1424da26a0932465c1a1189506160c29084913b169c98e48918d2a3a5a440c3e91269218e1d9913e90bf0f4c85e485d805a056241ec48d14f51fe6246896a8fb301c48d847858516482a3bac2671be51cbe1ed89fe8dc717cc8ef45838dbe380217bc3c32681036622f900880a703640298bf884a71c2c3ff424b8f261e6412940538dc61cbc17b80d90496014c5d08be317f62d6428885b915ce1024b0885828e5f092c06c872f00a516166f784b70c1a06849c281290b091d462f992708e5f2f8c288872e8dc7014c06c824b082f2f8c2878bf68497036420b80530ea22d6412582f717f61dd4979961084972fe45d083c10c1a2fdc28a8ae70dc62fc429585c7049644044478c230f8a543a371c5f30b6a1b8a3a8c41701b22fe45d08751268a2fec0e9802d1716128c2c68bc511be068448a87cf267a2fc23a8c0d900a62fdc28a872f83a62b9a383c5090a062faa2cccb61182e17fc8d744019f9a136a0f3d3890e0e1a7c90840d98bea014c284850b0a06105c200872f01b22e7c5728b5717da0bdc5f785830b6a10245f240d980a6105c281850b0a1217d4200872f05ee036456b877515e5036617b841701b21dd45b187510b32079c5a7459996c617f41e284470c1a1694a6584db0a5626542cc884b0f7a1f1451e834f2bba2d420f3c5fd078a18346f886232b361c644a287a32712550c973884b0bde29e451e86550b1a066c5a88b4b169a079c1c48221183d1dd61e287748ea32d8c5a9930b0812532a06cc2f7082e2d9460c80590ea20e141c08b7f177e028c06c866a8ea30f0c2ff934109aa060c3e78b3280b30ee41db8b9700b22efa397cba916c22fac1e087850ea21cbc5e6478596c2305c3bac20725e62ca23a8cc150f8641f42ac85a50b6a44042958c008e5f111c2ff8ba907823054306837b0dc616942da8c010a561f3c2cc81830f463f1c9a09003110d1b8e2ac809c8db701440a6440180a6142c281840103a62b92326c3f52449100636d85f500a6142c20b86e30802074c56e44018bfa0f14200802d15b619341dc81a10bb21f3c44b44018bfa0f1408e938527121c6439787350802202c2fc8995046605fa371d34503a62bca36dc0530a12142c0e98aee8cb7208499385f88c230f4432d4417882e2f52204d5a50812092e12588cb028e06da2c1c3cf0c320c346f893310b063a3220bc0530a06105c5e945838e3203ec0c187a309f6092c63a44178bea160c20b86108cd71ff437b870324861fec3069005150221fa04ed3311d1a03ec0c1809c8cb7111c3068fcf1f9607040df80fb03064e2487e87192a12168a308cb9d16aa2f841e792f3244e081e9988df101f6081a2c1c58317a917e60f887fa8b07014c285858288030f3c200458383a62b8a200cccb0801105e17b841700a515667469331030603ec05d441797aa14245ee4179ab4a044204ec60d088e4e2487e8de50b45014e2c1855900a60f0c2ff8179013a18645d08bab0bea318c312945910be48745cc8939128a03ec38c87a31f9e212c0df8183082e17e402cc61900b216760758a930e16332220bc8332b321fec3fe8b810f2a105a2c1c179013a2eb2029c17900a6))) (q (ReplayFast.packedGroup 6 0x1bd42808d0886cf17d457985fd0c4a251442581d506ce2b8a18cc049007a335418d802d0bea2e145cb83cb23121eb45ca420d807a012466a831b0bea44e418c81d5041a29045e883bf2b324094790420d8bea2f845e083cb04190c6666a802d15b62e5c4e789391f960c621b3c8e115c10c6e0e98048840f1d2c09692c482f31d8c68340e787163fb202cc0a30299012602c817916aa17d401e8049005a2b5c5a6850b148217845b288b516c10126073820700b22d840bc8b55007a2d8c9418b4d0772012452b91c10e961f3c5a987a316ae0efc1bd8eda840f039c45a803c81cf016401e817901ce2d842848b5516ca0f142fe85f50c4a24e44a28fcb1096047cacc8b4d001e2d4c9128b6281cf081c5b285fd16aa17d43128939128a3f2c4258b63078a48945a980e72b322d320bcc03d02f2183c3a589ae82f300f402c8b650bfa077c0168ad7169a0c6c02c802d169a2d8437a8ad701a2142c2fe85f50c4a24ec49f890510da211c0bc431b8a1603442fa882d0ff61ff431286ed1276241426884a90c1a1cf484593f1069d081e281876916ad0166103861900b20792124cbdf15122e5202ccedd00b1081e02c820703be0d9c01e86190636102412485f50972516407d874b07c6183c83382dd096a1efc1d98293072a07c456844b98bea17fc312893f108e2f7c5ee8bc1170e0f2437a9257140e2dbc07d874b096b0f8c30784b920cd102601e836703be17d42ff8625128a212c49c88c30c1e10245ef8bb1096a2f04172889b0792281c07d874b20ce412c16d44b583be26e401e440987862a245ca8a3d17050c6e18d805886cf00f4281850911aa2faa18dd2830079081e01e88b500b3186418d81e5063601642ff85f5007a081c5f08c170a124e7ca2c894501f6212c5448b97001e0a2c5e89475177e03ac7f8938316fd0c561b882a71709081e18a8059040e24e47e59397128a212c18d803d03660c6454483f6862b01641038939128a212c18d803d1f9634949cb861910660fdc4e18a930ffa53e418a431b80b217fc2fa81df005a25ac312831b127624fc60b8af3172e2414436884706cd0c6e30c85f50bfe18941ac8938840f17fc2fa803d0c4a4e7c31185030b4a2fac08f918080b3081c9b4803d040e17fc18d8be10f22306402c83c3127225147e7884b1f8e070499592d9030603ec1b8838517a249ac5bf431b8bfe17d430c8359007a24e4311873d08121f3c4bd420783be00b42ff85f5007a20b43fe86ed040e2bcc5cb850b01a2189449d890509a2133c25485e70822183439e8def0be22ccc25f420783be00f42fa83d10636140c2858ae5096a081a18dc619105a1ff41e886f7158a17fc2fa862520da281c49c871901f60c6c16d4a158e6e52a24ffc3d5022227fc39b86c704ee0b6c16c8071222a0a440f781b6941f1cf460f45ed878a56621b3c0d10dea05e6268813f0eb612a407d817886b33f2c9cb87a3257a1c647e7934301f6577c0c1838f0bda0c5c89041bd84524b6c1b38183037a0d62501c3db21790c6e4ff831b22420e3a4ffc82d2c462b544f9c237045a0e4a024c8d5009127be11c82da939b0a2c0758e8093870a2c50b49bda53206da41ac7fd0ffe20cc3c98799150a15fa06ac83501a912e616e93150f721efca5183b30526382456781f1097126ee1148cc3241526e630c824987b6047c52b800f049126ce3fe86470bf126a61ed82eb076a0a443db8237046a341c0f88c6b159e1c0c85d499b87b60b6c98a823503dd25be0758c3083673f2c95e87191f9e4d0c07d8a6b07b60a9c11a8229262a0e5c56781b3036d23861df959891ab1d2c3e748b59042338a073c3db051630c400780e701b60464018903b1f61220e423925690cf142437a92568f9f047c9c44771958a0f54145962f2c4a1c2c3e7863504da1dc2402c11f001d1f3e38593ea8f2317d431190250ed3047c39e93888e0f20b4715464b8c1e4f1a30dc3871abd06662848199116a23022ccd5a7006106662fa891511aa4a92097c5fd2a4e2012029c3cf0fde352a01ec03d1742066401e80530b3217cc5738bf11dba07542958bfb16b2547c5fb8317025e169457f412f80a600f40cc802d0b32186c14083cf0be6175430c8349020a3f3c44592391fb224e44c987a30e32189c288882d0ff6192c693812f09b5192e306861925e60c5c1258b2d2635186e2f98ca5062e075461492f3071e192c6514599833200f40298ae70c362fdc28a884d0b31186e01e819915ce014c2268bfb17f2186c2dc85b517c62fc497985988c374b3c2ccc1d516b115662dc8be287af081c2fe880125e60f5a280c71909a212a49d444d3972a16d45c644b5949a225c56b92f315e510a62268bac80932d8c2dc8b56807b014c024803d0a06142c0ef8ae4813b06847d88730807b014c04e803c863718341c793a508a614c41a741e797de16cc60241c78c3246e201ec04912de17d4029803d0e0e07540e38bef0b72316a0e3c97b0b4a17f4312893910ce308201ec96f007a305c0f3803d00920664591862712de014c5d6860d127e211c01685f503aa0c5c0e3876916122d2437a8f4e807b01240cc8b230c4e24e402981e7007a075418b838f16c100f60f3804903322c8c4b780530bea28d401681d5062e0c6c01e43179bde12dcad2845308aa044428041e78092066459186190ba6) (q (ReplayFast.packedGroup 6 0x2f7460a92eb182e0a2c0bf81d716c256e45e687ad1fb64e5a0bfc38106f62eec5018bcc8283075c975814117aa2fec5ac8bf92b72288c5e2899506f605fa0a0c1d703c20acc514814115c62d5428695b907ee2f0491c93972a4603ec4c980cf1116577c0c1862f17be53448c0845317a6321c3598f2a82830acc31781e1056628a40eb828b04da2bc45b1850d1e521814adc8bcf2a46033c1a88611088e46044348f1d01f60504536923886a332f43698bec84db0a2c51a8ad70a1a0d44136838106f62d445018b52946b0a2c65f8a1d2b7228d4286835104da0dc4119925502da3fc251acae12a461eb4067923901f646049978cbd142e2b94229819f0d66321c4fa4a29a5d60a2c5f08c1915e61434317835104da0e041bd8bbf14062f42136c6ad07e63c0c46e826d108e53a49a343519e523cac86787d70fc61fd47998f0321ae0d4486f4a23ab724e5c3d68bc48b37166c2cf8531218e41ba4e2ca0316d91b4e4e28f150da61a6c2308f1c93eb3e2c7d5847b1ba51b4e3698fe113e9287638894ae89ef0e5c5018394856705ac0f082b3143a46b479a85c90a1a05645788af315ba1eac3918f571bca3d42159ca1d03ae0a2c0f087fd0dfe1fec33a94a7235a18ac2e4924d1446005c0f894f91c2e0acc0b984f694470a2c9848c8307b60e4411981a91eda3a14286908e89ef07c4501816d0e92112470b81a909ee17bc0b14a1d83c23cd450bc5050a1a2b924f4c28b07b6392a44ac41317ad224e60c838516fd21d64f4888121ee0e0c5ef43af973a285c5d54205973a08145d5416b904627741d883af039e06543fe87fb05f24214a7c8a81056606d41908395048e0a6478d8eaf1cca010c9a98893112a21d442b816b000a053c0058151082625740488e7f00e636ba0c9c1050325285e1c08b989413075c5a749cd83ae2d324e1c1d716c926f60eb8b5893732b340f79263006126de0eb8ad6935f075c5b045dda6f217743e644d1a12a134414b40b9817203e24cdc23f05e208ba396c821264e17e431e872c91fb0edc74187e90eae0bea470c3df103e4eec1b747818f261e64556472d8e6639c20ecc3db133607622eed0830e5a51cc9bc83e50ef21e04b1783b5052e4fb42ee48d583be056241ace031d763ce23e7c3b90f23142497c473990421ce450487fd21fe1de455d834e8f0b0f7c11847698712556a121d3271042090c38187fc8c9b49849f2464b8a122ae22f3c3e5155e37e2118c2eb28de08c22eec01f1bf1005e00b801501e231aa2acc03d02b114ee175817d27ca56541c4911689a30a6c2684501823e08a416f44d1ab764f9a118c2eb07be0e2492981f10f8208c482944c18e221fd437f8ab313d62ab225fc69f19210d36114920b05b62854149834c845f31bc0908784812f03ac1c482031fe253741468acf012e08bc93e44b9818a13044de420d81d60832182c3b703f203041d58304896b034437a875f0546322c0a1441785d60e24a478ab121d1103656691b7038a04a4091865903de498a198c3a5199d0c665e68a59161508864d58a5d136e01fc8739576843f088465b42158f5e087a106cacd036e05d410381ef15364a42103c11b013205320ecc1b70e7a14ec6b484fb1c460a4c0888ef90ffd06ce4d483968093130431b403d809200f40d98207009207645ea8619007a06cc10a8ae7041a17cc5f888b517ee14545fc900517660e041f988dd108e0c645e283bf06610c6645a857f11fa20d2106c04903b22f5410a802d17160ee457381b3007a08345fb851525f2081a10ac03d03660f8c307804903b22f541068215063217542ed85dd0be62fc40e9900516b22fe45d983c3076e0e0451e82f711ae237c0c18fcf118624540e0862701f6169489387a30f86223c5e282e5260a50ea18cc1b3041a085402481d917aa00f40e98b590bfe0f0ca2c862501f6251442595991716273498f9285178a3854a3a8bb2841b00f445a81b380922fec0d9802d171607645ea83b9078a0fc446b8fcb007a18645fc9225081a2f120d9c04917f60c64024820d0be62fc48028bb3007a074c5ac81d917aa2fe46a388d71f9606cc9128bc4841b01240ec8bd5078a2fe420b8bc50f5a46240e9820c882f01245fc803d03b22f5408f83c519aa003c5ac820d17160cc4544431980922fec01e804903b22f545fc896f17160ee420b8049007a074c5ac8bf903b22f541e281b30632235c99e8a3d17e240145d9441787962f12206ccd503c91026287862687af0f141e18c4e8797193496c43678366235a18dc0c518d50c6649c840d1289076602481d91dba2fea103c20716b10856024803d11aa105a0ecc04917f207645fb861903be2b9c28a81d516b20d6449c83190ab2189a106c04916b2085420b41d9841a012401e831b16b2076457391392a8d0c6e024803d0c962fec2fe820d03be2b9c2888be30c2224e45fc83198bfa01249798a2d17e108561e883d6841b07540ef802d105a00f43258049158a2d645fd8bf907a21fec3fe87870dee1c0c10a8bc5041a1eb45f885f3231108565c58e2b279a2ecc10a8b72841b40141c9804f13fd0126024803d06360834281850b12d644e4572420d809200f4103803d0092335418d81b9041a0c641b383cb182e178480743cb809200f40ea831906363354106836701a204b42fa8a41139e2f745e0893b120a) (ReplayFast.packedGroup 6 0x1e1c50182eb1dc60c9a089c1e103ae0af40898b9718322d9457986f507722a2428680d111b22374457890510da211c66784cf027e050c3af92570eb60a1408086ae8227075c1e2811316c62d3456b86f52b32143406888d711b223747e5890510da211c92d84cf02863d3c0678411010e07b45ab4113878a05040bf811315b614344e488d711b223747e78fcb1232211caef934324b64af49cb86b103060194067871b0e3e1e8c3d287ad128e115c994887b171a2e240c885f70b6e104c0aa81510a8d05fe0a083c50dea566446b88d911ba3f3c7e588af108e577c9a1925b257a4e5c7a7818301f6033c38c87a30f5a05fc1ed8de3259608d4a9882a7262a09fc1cb831b1a2105fe9948bc2828309245ca8af111ae236446e86f50a1a03447e78fcb115e241443688470ebe0a8c26781432bbe4e5c342866308fa09648c98a708227351c1f9865517060dec5b38a9d170900260a0817f0012044a0b5c8d71f9e07845778349135d044e60a8b7b17ba2ea40f081bb15de305c32a81d711ae06345b04009828207840048bd5173a2b8c0b5832317c100260f0817f0282066c4118009174213dc5734009904607840e18113138626dc28683f700120e140eb8b4a822706e40c281132a3e0dc4136418587822dfc4498af30a1a04140c2884901122fba0e1c82303c22eac5d68b6915ba19541e2850d11ae28241d883ae833705fc0a087fb0ffa0acc3c386ed16e62fe45d083850caa1ad446e88db108e21143ac87e70e321c8c3d1822517f505fe0a0817f17522f745fb8c1503c22bbc0dd8c17038626bc1e083490c0a041444493ad247238c445d839d076e1e8c3d587ad06e20b0c5dd8c09179a0874101921520a60dac61d819b03461fd44ae82b88387078457783c10ff61ff43c386ff03ae2d841a48605020a2214444888b275a48e471889191176264c1ce83b70f461eac3d687db06e24af41618bbb18122f3438c821d04064ce42fc82eb0642300422981650bee153c35584130d922faa0ddc1e115de30541e0860b039e208c5468c8f179a2d841bd8105037622247e788bb11ae0cb41f581c3076e30246a68bba8377323c5b081050ffa1bfc33a945b037630240c18e1f1a9a205c1a58923133d05fe0a0817f17420784573835109ef2feca8f89bc86a307845738bd507822fe430581cf10462a346478bc50ffa19d45ac837b0dfe04141f98e3911ae180c7e78bf30376387c6a6818312460e4453c8e4c82ff05040b582b302fe2e745f081e115c60c8ea8f892a82ff07840bf8323136e143450483f700120dc41c0837b03ae2d4c1a88b5087ef1c8c1e281e107e6235c46e8fcb108e539c403875d0eb6033c3d186ed0ffe002435686b307ee1724223916f1de90fde0eb8b56864707840bf83c506461434a8f8bab075e0ec446b8d4707e62e641b8835104090ec63028fcb0c22496c0ac43af975607845cf83b106e20ebc99c8c93174616dc2098ca887631acc1e283f311ae237446d8fcf1f96211c42295df24b64e5c7a78183019e1e8c37684570ffe2e8c3c395f8864718141e28af115ba1c8c95f8113157e51fc4c6899106e20e041bd839d0306246445d8adf15c20b147ec820326720bac10e80fb06462ba419083650f0e1fd42fb816502e60ec47f582b9019e257449a8a1719562b920bfcc19175a270c0f08af30a1a0f04082817f030a0dc41c0837b177e2f441a8c203254507b62e49498830b18241f98e391092235c30180871f9e033c0dd85c9088e060ca4c9251150105fe0f08af30a1a2fbc0bf8381177e06146498c0501ae16dc654417f8a1a21bc42480c5010e06dc317894f1dd105060a0817f16f62f749758c17078a2fdc1458c150caa0e1446b84f71f9e3f2c0eb925b16c23024aef939703061e8c22b932918022a0436c8beb08261adc7ae417f8282078414592eb02fe2f545fd8b7315ce2fe41e28655070a1ad446b8fcb1186496c5f981ed16b20e3c223819f0db22f8c27b85ea83db0a2c1f08cd526c20ed45e2818305c649020bfd2eb0282078414582bd0566075c27b817f17be2b8c5f08b6f16aa143435a81ed06563f9c5d883831ed21fdc36c8f7b0daa11742248eeb11223d820f6cbdf07ee2f049cb837d131e264442288471c6505fe14584f703ae4bac0bf83c504da14340f68b6316960d4432a86b511ae237446d8fcb108e211492d875d24ae38cc06788030dda1ffc3c387ed0b4a136c36c8b57015a17ae0448db683db4bac0eb828b09ee05fc136850d078a18140f6924d0da60f6c7f389e920aa22045de83f3076e235c17b9273030608dc11a89cb137225742f58c468da72df45e795232706033c46b838f1f9e3f2c8d08447062e577c9cb8bed18062a0419d84131de507b697581d702fe0a2c27b826d0a1a0f141a883f311ae3f3c7e595df24b64e5c0c180cf0f461eb422b8a8103da0f6c7f3857720aa2c4c035862f0fee3daa0f6c45716da2f1c35a93290db207b45e14351870a22041bd89c484db0f145788ad715b20e1432a86b511ae3f3c7e595df24b64e5c0c180cf0f464ca422b86d915ca2a0457481ed88263d720bfc2bd0532286460c8b6515e62dfc44986550d6a06bc1e1850d11b2237446d8847108a495c3ae86b11c661bbc345872b12be25944a387f10f4e1ddc5e88fe7177e0edc42d81ed01fa032443741418282)))) (q (q (ReplayFast.packedGroup 6 0xb3a0bacbdb182252446a38367180d02ee0e98b5f01762e440b5cc1102d641c4609416b8e162f6c4da80eb0ffe059415d878703ee0c7c5dc83b70702351c7f7830a81772e9c5ed80bb01a71ce460940bb9822163446b8fcb06b254746034009801202ec60880d315da019c4128c1302d605d45d3817f07aa0a2c1da82e3012a2ee41e894ef043a06145e587ad2195061614589e9190a08dc11a895d13963fe20bac0bb0012034c5768067104a304c607951f02fd05ae05d8009181e30440698aed17ea143404a8bb900ce2e4437a80d102d62de44128c13077605d40bfc1d516bd05d604a8bb92a3e2e9c1ea928d219a2f2a0b5d257280e27da0a0c28314ea2ee48428bfe81a7077c05dc00917b602ec5768067181e2fd40f2961b18224bc404a8bb9076e0e040698b9107e62374423886d11b2246445f88d71172143480f8ba707824f8c3908141179605ac0db80c501e2037c9b780fb1bf20afc0c18c070f5e246a0b5c09517720b94286838107e6237442386b111b222fc1db8a0502ca0c243c3878d0f161ffc5ff89470dda2b340ba89510ebe495c7a78731266a299a0a0d01f174e02545dc840d17fe17dc0a08165036e0314078936f01f646da0a0c78d0c2e58c41848c0707560b8c0d087c311c1034e1f988dd108e236445786170a1a1bd40688ccf0eb626fc43740bb83a600245fa816b017626d43fd87fd0e220504609878702ca1bfc3768bdb16be0f0c60880d3177242142fc8bff0bee26246038453071e235c32a83f316f2025ca2940d380122f6ca4895cb01a5050637d95d7028105ae0e980bb001203ac4da8bdb16be0f0c0b586ed0ffe53843ff8787136a05940758c1117b62ee41db838107e2236445f830b03ee0aea0b5c009106602ec30989b51822034c5dc817d150205ac207810082d72ffc5fa8be90ba657642098f16820326d40b980170c2603ac899810110261d1468389cb280a081c54d41558d6a3dc41c48b78820313f427d84b708962b3a069c009017626d40b28bdb16be0f0c6078bf5076e0fc446b88d911ba3f3c48c88471e9e2fa406980fb022e052408d81c103de17542ef860317fe2a04603878d25d25262069cf4f17d203ac06987190eb21ad402c8b78817700245ed8c0f17222fd437a8c1103a62d7c1e18a8911ae23747e78fcb108e3d3c5f480bb0ffa1fec33a87170dbe1b84aa18c0724b6348c60986fb179502ee0048c11181e2fd45c886f517b6074c5af8a8911ba211c7a78be911b2246445788d711720f0c4198101174e0a0497180c1018a07dc30981b70176495c3ad875f16f21c6435680a302aa13ec27e80d3089612dc6358bb882ab03ec81382c281a705949c484fb09fa301c22584b703de2ffc2fb9630817700246078bf517221bd454488d9115e2e9c97180c5036e0594140891911ae3f3c1e181af098e131405d80fb022e046c0e08c6b03de177c2f18bb917fe0bec2a640bb8012303c5fa8b910dea304454488d9115e2e9c97184c5098e03140db816511ba211c7a78be91232235c7e783c301a62ee40be8bff0226301c05d91bb030616948de81be822716ac9d140d380122fd46078ba717221bd454488dd108e3d3c5f4913311b222bc97184c5098e03140db81650196034c14080c1123222fc46b8fcf078606bc50281f916f2028c0898bcb02aa301c30181c1037e04240c388392c622ffc3c087ff0e2e19dc6b182fb1b8505561c091bb0b4a171c4838bfe82270a0c0668c070f1a46ec2e38bfe820330445c886f517b62d7c54488dd108e3d3c5f488db108a235c7e78c110c26047c02191c10e9613f43d19389096e301c6918bcb0a022de463b86b50fd61f9c2d285ab0f0e268c5ff404382321d2c9dc400983c600240218bdd020230549758ba910462e4c5fb87fd22be1bb45e6837b0856236445792e301a20784577410180862f7460b8b9302022ea40b5858c8203010c5ee8c15078a2e4c1dc8bf703ae2d840808fcf1f96577c9a1925b257a4e5c0c180fb18121c643d187ad08ae2f3454092cb1bc62dec11a838507d6078446e8aef10da48c434081ed17d504061e293f51725010e021810117aa2e745c386f50226208c64789dd16aa0ef40f08ae30a1a03440c94113973a0a045f081d716aa4aa40f08ae28203010c0808ba117162fe42c688d702262fec4118a8d22be1ff45e286ed06f64c0406281b702834a2c78841139f964afc4de4101808604040898b81172e078456d951f1399040602181010227182c8af8823151a1ff433a87170dbe1b8411285f12b7615f48d641018dea07840808bad1eaa2bca080c3b9078a0fc446b8fcb0202034456e92bf136d04061dc83c507e22374423886d11b2241446b8fcb0dea4c045d58add24b63d3c2868143019e2e7c2678087082207b2021c113170e07845ea81d725d62d5457180d10a1a2f847f9810101fa03ec1e886f513c62f7c0a0815924b626344c88993115e2414436884711160a8c267814324ae3d3caef8043030e20e20a0c60507a248fc38c814127122f4a0a0cf4f12ce25a41c78905062e22542674113a5d6075c0898b8b17f22fec5ac83d71512235c46c88dd11b63f3c7e588af117e229c42295df2686496c95e9397030603ec5f987190f461eb4994838f08ae2f145f1845517e2378c96586b30b6e08745b9838514ee097c3f68bb303ee) (q (ReplayFast.packedGroup 6 0x1fea0a9c28b07c6003c0a38ff91d0241544e58a85046e3d1a0a0c73f142638b470f89fa81a70a3494840cb89561c7437782870a51031e3d88bce817703ec878401b930e13f2004c00903c6006a05acb950f562e3a009cbab0f562e92004c01b00124974009405386f22f3a009c01b0012004c02980b503c22f545fc8b7311462fec32a88db108a235c1c283c511462fec41581d70ff62d643c391ad07621694a648be2816b014c5c58bd511462fec41581d70ffa2d6437b80d280a720ac02981e115c602d45b780bb17a602b42838ef0817720ac8d685a50c12228c5f081d716aa0f443fe86f70e061fec5ef81e10b92172c0678bd715021eac53a887f287e2f041cb93090f42060c1ed80af28f102d639e8c1f18ba2f4a029c1e100a602d456d882b235a3cd428385c9171102d6029882b03c2075c05a8ad70c0e18c479a85c90a0e2d5a05ac1e100a602d441587fd0dee1bb40658141018e1cf48d6876f14b6172483280ad0175031e06883b91512383446b88d92bd606d48c88fcf1f9622bc4828e651b5e577c9a19397018e34440a8813700ba1e943d4828512f9050641580d39512235c7e78fcb14d608a411685f90329032e1dc8af101962b641c28f11059e06cc1ca40cb8196235c6a392d915be2a7457040cb9f9e3f2c9cb8a6b0f5a08a457040bb96fa300c5f684130a0e02246de40b580a607844518af301a2228c60c83b91056075c3fe87fb16ca1bb437b83c3016a2dfc44980cb07d62efc46e886d246219ac5f740b58786034441588a3016a4e4c1bd838117a22efc39787c50bf102d6451882b016a236446e890510da133c09f80fb0e7a307c12580d680a720ac0f088a3019e014c5cb8b95078a1eaca48925b170626344c78995210a2464422884b0ff61ff45c686550f0e1e542fb85ab1fd62d9c3f2834f0fd20594356822d142a0dc4a5281b680a707840678053078a075c05d8b632b3e496a05dc1e1019e014c41583c52a46034c0a0959911ae3f3c7e5925b14d602ec5e7414185f20e5c4408f1081a7548c069813b9b22291a069c3b921022f3a065c9f706fe22bcb1640bb93522ef2029c8a315e6034441588a303ae1ff43fd8b650dda1bdc1e1860300a602d4b1a80fb142a044439e8c1f144d02d62838a0f17dd014e1e18b7f11264e4c46b88d91f9e22bc69189f71a222f445df827f1405004e00d800900a602d40098bd517422fec57389bd14362e2a009c0b500262e0441587fd0dda075c5d58b4f15ba03445ce8bad078a2a2446b88d91f9e3f2c1d889052bbe461492d8b9f03061e8c067817108ae2e8a009c0b500262f845718b871056182406882810ffa1fec49586ed0e061bdc08283491fe6221428388af17a60a94a6383bb150221fc5d8401383ae02d40098b9710561ff437b8b950c122d3456d83491116264c7e788d7020a20ac6a3951d0caa48e495e8b83019e2d9c3d187190bf2114c363845921e9004e05d882b002502ee05a8af315ae20ac3fe87fb0dda18243188af10b4a1e1c30281af0fde0ee414083c10b1a4c0446b88d9018a032c7e78fcb119a22bc48c81b70382577c95e8809018205942ae810902a61c9c39287a515d219442a540b581762e845ea8b8b104e4d14a6a85e916b22f140ac80b51f9e235c215837b17f102ee05d8b87173a2b8c068860b104e4d14a6a85e916aa2f044ee8159079a0414301963517be141c53a936d298e2f5a05dc0bb1702209c9a294d50bd22d3c5cd81590786348c7e788d7040a4e4a05dc99701762d345ca882729aa17a45c281591fa229d45c19085171902ee413858d11ae3f3c05d80b50bd2033a05dc01315ad02d6691945b29aa2b82029c1e1003500e64168770803700e40049249007202d401c81d516be06bc0298039001220b45628b9107760be41ea8bf51822077c57680d10ffa1fec37687030dee013c05d8bcb07260f240a082e513fe304c5ff87a10fde18143d6801b04fe234c4ca8909101a05c438c8c1f17d102ee5c88bf515da034401c8053001220b456283bb07aa090c9e6817b18262de413f81f9054a37b445681ad1f9e36249a181371d41014e0298b5f03aa00e2029cb91182200e40048053016b2ee404a8dfc80a72e9c1e681af016a2f2c1bb82e5089a304c3d6860500a6263444288c5101a4d0c160833c816b0eec416828123f24f346098b7903f21ff40ef86ed15da0fb4150409d87820dcc1728a69085500e601c8bdb1822002405d8aed012a2ee41c0809d0592304c1e294911a8e301c46b88c319aa2f2c17287ad200d027600480bb03c900e600480bb15da02545dc8bdb076e2e9c1e08c1107020fac46b8fcf01a62d7c9a28c13007230cc5e5403997b630445fa800901762bb404a8bb9076e2e9c1e0838107d6235c7e780d316be4d146098fcb2a3a301c46d8845140a0f749c28585034203ec0948bff0f1a00e45c8870b04a64c2404e83970c6a0904828409d8e164e1409481a107ba18546248a11013a33ac0ad85a514f21e8c9274039876e0f041f588dd10da236445f88af11ae22e4068828125c606c409f813b060e0b0c28384bd00c200e40fc80b51071034e004834901a502ee0b581d317b62e441dc80bb18222d7c1e181751796575c0a08c130c0a1eb49684141916a20840a08c0682eb2d7c05d8bdb17220ee41218c1302ea2ee454e89a918ee) (ReplayFast.packedGroup 6 0x2e6a05cc1d101722b7a0e8c0b9177a0f041f486190c2a0c2c016885d252e17ec2d78bb30bea142c51885d914aa24e449d893f07420e7c1198fcb123a246443683dd081a190c2e68bb5177e14949a288ab177612a425c936f01f646dc0e880f10306260c2bc8e18861702e41e083e90616033c2fd831717060d445d9431781722ef41f4830b019e16bc2fd861507821864257917b0be20c5c41989df0b9a0cf42f98bb4862f1fec9888f408617186401e89d122f64d6c4bd85d31e8220cc4658233047b0e447824195912e401489640b98c2a02e41e083e90c32065411e802d01be4a5c067912d15ce2cbc2fd8af115d225ac94f8939128a212c2ec8a550caa0e841cf837115b20dec64f8304847b0fa41e08195054e033c2fd912d06162b9c2fa823c86170fa41e08195054e033c2fd912d066a08f42f98ae8847b08f42ec42a78c2a186480289ad007a274444b9461095e174c32c830b270a20cca628a2114261d14322419587d206548bd803d019e44b45788af315ce1eac2fa952884631eaca944211802e1c547fb936b01ee4efc9e08e1d28661e543cd92f102e634ac18e831f193e185c8628211298a539468c8a9a817302e442e802d07820fa430c8615252e005c18b80df1b260a9c1f28349027a189c52a8939128a0dc41c2837b109627841d0839f06b217d418282311b1e46dc9fc8d86860b17ec5b68bc7060a149493d82ec86b32f141188b7286930f94016861907d2185406f8d930b9a4a5c00b885d0bf62fe460186bb18d23054292889d0bb200bc49c893b127e0e841cf83711156246443684a9097204fc176887101f60c1404391b716fa29fc76f42a7805a186430a80df106632ca06fc0170f3a4214aee933902fa44449f28a9325e24fbc193839501be271c17793f3054d0c5e94b83c1032a52dc7c98d93010e0c5c1a4923b113a142c5f84349a96e0f0449c89451f96212c92d865507e630145fd8b7f06e2142ca5c8304862f17ec60c8bf9180631a43f789cf0a1614942ec893b10e20e7c48c84b90c6d02e61e083e9069200f406785fb06b20c5cb0a803d0c3217341f480cf0b5e17ec51885d9127224ec4a283a1073e0ee47e5891910962e2c5c6925b07e614945cb837106f618dc25c8b8505d6363c70185a901710c5eaee911127ca1bb4062930117160c5c5c24359972a2fe41a8c3b90bea564a1a4c3c107d218648bd832d019e17ec19a8d930b9a0cf42f983490b1a2e321a4c33522f6237c48a840b18010cf62ec83b9172614547944335a8c218542aa432da2f6518430c9005135a2744185865912f6174c9788833057e35ac07094f68647245451843178a162a42185c03d0c3212bc32c93d31bde0c262e9897b1e810c16101832124a605943c386e285f73d2464e8dae849743ec12542cf8822406a159c2b305870b0c6a789f4858711cc23f84811b810ae66e993b508da3722159ccf31ba1027e71185668133027c04c8030854f442ca7289ca854703ac3fd8ff112b10a3e34f806a851b1c2c14782530f320a32147c79304a50a36528894329d902ee05d800903db03bc9bf419590421cb484181950e661772057c0af0d4e0b6a0cbc5250b5615d205dc0bb080e002208ec3e5023a355c0f6819d032e27c2143d5011ea102ee0ef80ba850b0554b1040bb97b602ec607426d8be214c4543425f907a053212cc42f09c1092e87792a709c909262d8924a84831bb40604237895e17c42c78e06846b1854257811d1aae17c467290fc840b0dc4ac041ed93ce406a0e7c60f095e073cad38117023627c401891f509c23b1c02a86fd00ae050470f923d103e1fd475941cf8c1e12bc8be8e072b4e11544f88ec71c5a14c4a6d41c3917a43c20ddca4f0c2645f4a048e2c8367184c08f95d0801b003472a41ad8dfa1c3c32b41758f76475432b870f0ff905c63fd87fd0cea1bea0aac60d01da12bc4ed81cc819b0ed4166836e817700240e98b9116be0ee405d8c130c0a2a2455f88d7174e047c7e59397257a1c644328c070f56304205dc1d316be0f0c5c883b92c4205940768c1101762f2c96c88d711b23f3c45f8d23180e183c0668bb902aa2e9c0b890670e8e1d0468381f10e1e27ec64441718f721efc4478c8918fe1c3c68341559f9e348c603828102e203ec25793d303990336066878d26b62ffa05dc3df17220ee40e98b5f01da58846088a8911ae23747e78847017614ec6c78bff02aa0a44635823502ea301c0d18a2e82eb0f0c30185ab037e060caad876919be0dc40ba8b7882ab363c29d8c1101da5884a0986131d323b1c37d81cd0dda1bf43fa89db155a195c2e68a0102aa52aa05dcb9103a62d7c6088a8911ae22e41e180ed2c4206b4603857f0e32295c5c88ba7017606ca0d6cbb907022e440e98b5f1512236c42288d9117e235c7e783c32c420594076860327ae06fc07d81830366573c0dd8bff149e07bc11a81ad0ffe3ae43c98657150a378a0d6c8bf115e1bb437e83050cae06b20ddc78d26464adc3d181ad835a2de20d9c3df095e184c80d917d039a41fc02a8cd1030106c6140858d267e03020d6c3db1375013e94e804e83370ecc1778d94815f4c9c0579362832b2084515865a83271fd4abf416b906605aa0c8c3b314c1063617587c10cae07c4553417f8ffe1e04147949c82eb1ad44ec41719f9e0cd20b5c7fd2336))) (q (q (ReplayFast.packedGroup 6 0x1600281730ad61864419830280b330049cf8bf0809317ec3118e8d128a062c4258bc115122e12002c01302e615ac9b48017032a1864002853b1b1e364c2e6805915023c5cb0a8d6f02620f340d793311d1a03ec0838109030e0124701913311d101262fd8623128a212c01f80492b32272406a40498bf62f5c5ea8525009101666c7827f0ad614ec6c982eb079a17eca30962100b22e54601875117bd01660b280ed0ad60f3402c85f3171a2f5cacc88d70c2647d418d88b9035a081c87388e080b303b42b58d93079a17ec31193311276251407d89191096016cacc865516ce016418d405b97ae0b3c0894005802605cc2b593690262005c0d481990422348c0c588871f9e231c49c889d05561e749f2817d02ee39ec0a58e5101ca3614002805b006e21cc41f885112e6022c099837d04290aae30c8d930b9a39e2108cbcd17822f145c282ab179d06662b581a90c323b9c6c985cd1cf2062c5e08bc704222e120cac1952bba4f9437680c516aa4c045a641958ad617ec6c98b55169a2d6c1e0875082e705cc46a8199032a077c0b9419582e6005c18b8194863312bc30691e326ca114c0e6c1f323e902e614080b8832b401401e8edd079a06540e685f306320cb459c8b3d16762c94391850f19550cb62ff94671f9e24e431385110a2a34ba18cc5ff27a6559407d871903823f3c44589391326189c95e8b3d0a2a35420cad005079a17fc2d2819512f62ccc2009466839b00f476e802d079a17fc9678e8d2662188c0c18939039a3f2c57992bf061a0c643d68b44833305cc00b801303320c5e81c803c8333077c8028b5b0be64014a65803d0c1a12bc2f88199079e07fca948df118be1e8c3d68719187a26ac0d1858f21e9066676e8b6482e705cc0cc801700260c5c1968b5d0bea033c30c8739181a0cf42ce8b8e867b302c1dc84a321f22f2429d8d92865b05cc5ec431782e60c5c5f94173862e00f204cd5610e12588407685cd02e6138c97f84b3096202646358d0708a21b14252431b9d3203b491743178026066418b8407019d0c5e14293688613104427242958be607fa10fc51510990666009801703320a542ff8309043e07b45f98c0917b2302c9cf894510960fcc32a837b16ee025c5e44309852a087c5ec861918120c2477393e517e603149c08b8e8613364c1e685ff17fa0a9e2f985d907722e3a14acb5d043f0a1401e419d8b660cb20c6c18d1d79005e5cc8013002e077c0ce8b4f043e15645d58add1742142c5378428843f40e40cec19d0ab22d3c5d58add027a29bc54c8bac833b2eac10f93bf01ee0674563421fa8c2186410f879d2bba4214527900527ca05f437e83fb07fa3aec26e80e106524254a028569042e01ac2e8845104bf1b2404d84a0843f2d3c2ff89611746469449c8fcb153246145d687ad17360e1c0c8885e839b03ec1e982eb10be26acb0c957b0f7a164cacb90e50dce2a520cec38d01ee087a00bc013033206745ce81cd007a2e945a78bab1742005c1e185f51d1a08c40c58bad0e5a2e6a0cec1cd007a2e745d28b4f17562ea45d085fb002e4e7c2fa89451342212c0c5819d0caa2e6c04b8b68839b07b430c81cd01ea25845ce8b4f17022e8c108c3b9039f17cc87c41cdac4e03b4b10946102e6073c2578613203607341038031022e097c27c419d95122e020ccc01326d1005e2b583171755004e0ea801700262e7200bc017002607545d8417584ea413c67441359042421200bc1d3002d04769ad811c825317bc094401783aa005a094ced10acd037e30c8308802f0d240098135005a033c2fd93450c2e18641088ae317be04f491d8939127e247443680df002e2f5c0948183038a4a548db87af178104a66fc80fb024604a418d813e826b4d1430c82a7019e0de409a817515c62e1c5ee8bd52222363c06886f50b9a20d20bac37915c62e1c5ee8bdf17aa2f0409e80d124761bd41e387af260624e40cc8acb01f6230c1cd82c11bf2060c1a241358c320a9c1b391110b9a363ca3080cf06f24d1409a829b27da3cec37e8f391e521d4c5ee41358c3232cc2e68617095e17c406783791bf20cf40ce815f1562260c79d891f052a3cf40ba8f3f026a2c843e88f3709f246cc80d41359c06390409a8f2886cf185c25785f128c20f941b38123025213421b3c61707ca37e400f815f28ba554c39f8297280a38b45278536854f4d1430b83e50c3200f44d689d126b60d9ca3087310ba635ac32c83f901c253dc153438f81f60afa1bcc5af17bd0d9e01e85a5244e05f4adb8563209108c62d782308693074c00981d506910d663d58af086a317cc1ff43498c322b8c5f08bdf069245ec5ee94330dda194a1a4c5fd15c600f45ea80cf0bea142c2d795272a390cf630a871922f90cd69148bc0865b1444310431f8b4e3012097c5af0f5604ba18bc5af17490c2e39a84af2812250c0f9842d09bd0aae2848235855648ea08ec3e5023a08d20e8c3b92a9102e638c8fd88027074c05c8013173103d63ce90852ac220ca009c0b915ba02e4185885d175616bc0168013268a2ea4017838506f60742009c3e90c3203d45d68013174217d4acd40f58e2a03d4a19430b87d20c2c9a2861917022ea428a85e117420cd419685cd1b263ca2185cb8117560fa45d683c52b32235c46f8fcb122a496c99e80cf200a2e8a0e8cb69193e) (ReplayFast.packedGroup 6 0x9bcac34215842a4c1a042d46105f20014ae782db0e921d0c68381f10e1e434c543942d010a01dc87e4085810a112c83042198c32068c0ac87cb003e06a46c985cd05f200141ea83fd28c208ac10c91a10f6508ae092812b04bd086616d82d70e921d0c1d9823e832b08ac11681952b9e0644869829303e1068e17c800503465184101419587aa416416a822d280a31fc0ca42078be63542101c60d095e34fa0d1c1a3040e18649e9821883470be400281a304060b3c306823684070be40028619003e068cae79461071a080c869930f04560b6c15594d700ee026c2e9860d0b350aae9e9906084070be4002879b0f2a080c91682db045a3822101c79b05f200143ca8a8683470be400283d503461ffc387819b07fa55fa0d1c2f9000a0f543cd879504060bac1c395cf2bda384c63581a30aed080e1fe87950f360be400283d504062a1c11cd22d05b608e47044259abda47d2108c46b1f45072617a8f2880673d240198dae82e70b6c16b86971c1103a6074817282530cd45f041218ad61f2c0638120803f074c00f41218c3217346c98fc0818f43240638c18803f007c09081290ad618648888cb2825304a40e4801f05f200148b881210ad6096410893e482f31e7c1888e12803f007c09482f9000a04b41f082eb0f6e45c44d482db0e6e05e2108cad326c1007e09481c902420be400282ab03a604b42b59361142a45c41f08211003e2b4c3db8c6b1a0e1d8ca0c42ab82520be4ae28004847f064c683420b8e6e27ba101c33707660a44af68c6a80eb01d405241c982520be4a3e80048323518484a412985f2001409682f9000a082c0c881210ad618640e982dd05564f940be81c90c2e420c9bc8df9060608fc3a0874728022b4c3e68b310f2e04a20e4c2f9000a4d8415581210ad60be4002819105ba1f2ca97817d27ca074c1f0821103922b4c145901d04060b5c15a8343064d072617c80050322072415582dd024215ac27f8a3b1c0d0b769de8416859f0e2493541998d921b3c035419183220be40029361024215ac17c800503aa0aac1f0817d22220e5410888632b1e1edc16b819905b90aae105812104b315ac170420b859e096430c81210ad60be400281d5106604b40e986f107c237e418187b7076a0aac14887ff082e1c5c56987f7041606dc635935900fe09da09ec96b027a2b9a167c2f9000a04b416742df93061ffa167c2f9000a0b3c6fc91c120620b7a181c3b305d6179a167c61903aa20ca155c79b0f2a07c454294a884bf31ac85395ec84b30be4002861903aa574c4194215845a1b2413d421187662aba090c1d50241081e9e9897a8333501454a41959a0e1c3c035419185f204b4002418d8e1255843cd87950a3631fc16d876b0d3a07c20b9c04b09c104d61488dea8243074c17c8005019e00f41f089ad28c20484ae782be823715ac6c985d70bea31a48118bc480b7169c5f84005800a05cc00b801300b604d438383d3070e077c175818d023624e444e853b18022ba4a8f8c0482373f3c910945b15e5025e3118a3102164e7c5fc405b800a077c009801702e6001409a805b0ad61f2c2b581a90c3240e4b11882d150217346c987fb0ffa3a1c7e08f970f2a15cc1a78fa508921a6c0cf90171f7a376c6c6903c80b7077c2b581a90bf618640c6811b1f9e24e444e805b02ee064404593c1012d06462fa896b0c4906365b08b6315ae2d9428a85af1d7e539a09aca990009046e69192ed15c103d6257811b022e27c412c80308133184c27f4097a7ca247ca30817d27ca4214aee879d149e0ff437e84dd0652085c4f285690ba2162c12f4005831a00140b98017002604d40ca809701323064a91853b179d026600b8173000a06340098135032a16bc04b8619033203d42fa853b0115025e2b58d930132300c60c85f3113a548c87c830d259e24e48fb8bcf07722bc41b880b5012e064412980eb12b102662b58d930c3206642fa85f317e2301404c87ab2af22ba20ccc3c10bf64b3c11886231d1a2bcc4a2818b10962f442c68655172e025c5bf41958e72001209ac3c10c322d8c09a8b65046217d42f98b591dce2d6a09ac13516b622744a2884b0b1a41c45a6418d802e004c5aa800502e60f3406ac61917be03545eb813501ea2f845ea81338bea08c206ac5f314ea08c45e0872d17c100160028173002e004c06a40d796aa348c5e040d58c32193406a80d7180217cc44e85a70a4a4b3c49d8aef12324a5c07589b517ee034c0b28acf0a8e104c080c20717d5035e30c864d01aa040494b813328661bb406b8c0504c62fc206bc3cd035e17ec2f9889d0b4e149499890f9259e07fc49d80fb07422bcc5fd8905123218dc07589b50a1212e406984cf15962b3c06b8719277104ce1e681af0bf615ac6c9818d18062fc402c85f5163e142449c89451d1a43e45748a551096062c1d083850266025c5ba418d8ad6364c1e681af0be6227474690f9127225140c1818b0742212c1f9837102660bac1ef946f031904ce1f983710ad62f145e785090caa184c1824101879a15ac30c8bdd13822f5c2f9889d0a4a3a3499892cf03fe24ec94b818b01f62b8c5f0891917aa2f044da817102ca04042a3841317a5035630c864d16aa2d845ad85f3113a169c4a281ff10962d941f98b63070a0dec5a5878516a5022e5e2952317f5016e5e395231809)) (q (ReplayFast.packedGroup 6 0x7400b825f17050c860ef801d007a074c5ac8b5d16aa2d441908b610a1242745b1432183a62d642fa8b55007a2d741908b65003a2d441db91f916c62d4c1df826e8643074c00e8b5116aa00f45ae949116c50c6e00e8049110247da18bcbd5173a098c5ee4313807a2e94604826306050c465c78b9729222e52186cba5173a2eb4a488baa861320cc1c88233018e3dfa0bfc00500262d420b8c171098205fa0cac7b1032906762f9819c860f00f45ae4305807a2f62167c615059d04f609e8008860700f45f942f78c024b52161c5a505850bd64bd95d884730f0c11c40dbac2a0022002c2f90009034e06d80d282f70f6c0bd42ef806a3c7a16ec82713a50b5e309867c859f4bec2aa42b58a122672105c5b90a1e17ec943820a85570bfc17e86e2855317cc2fd91092c6107f62858627127e211c49d8905115e034437a8867099e4c0c43881fd1e9e017488e410381fe040c41c41678f1a149c0b39292854f0e0c0fc830685471e341d6429ba342497a120c5fd048108de1e185ff046d0a4e4d895e084df17ec13742918bf617d49cf8a3118bd09be2d7937484db235c544425f8772163487c822111ad0966257834a8493247c8234241878a135211fc78705fe09043ff423987a20f346604219931a221449d82190c4508de1c08c78845b041c34587251fc908ae711824d21f908867e78fcb0433240caef40df86e6037a10bc16d099206c210ac5711ced082e1bb87af0491081e73b8f290ade3c720d1c78d0345081691483f528e9074633a834a83470ddcafb419b8dda03141844195a31a48a20bbc177253d064e2978098831b183413692de82371bd4284811b0c3d05de85f875e82db163499f81d081cb16bc0724121877243e208cc3d1046102be39d8821015e206208ac551074503961e4818b2046175c74640df83160bda045d1530d465502016c82d1589007600e82f9000a007c4b7801d05f2001400f802d2506007417c8005003e0a2c30c8833054500b60ef801f85f2001400e801f0c3200b430d81e4805b007c30c81e5003a0be40028d5f071a325400e82f9000a357c42e802d0f96031c1fe8f56803b007417c80051ab6022a061c03d1541022e045853b0185022e045803d003e030c00e82f9000a18643e581a92a5e05dc9f296232bba07941a780e5028e082a061c01d05f200146ad808b007a007cae0801d2c2a0be40028d9301be030c3118939128a3f3c425811516ca30345cb83c3237e3a3469183b901f6060c5e8932b059e224a08ac01d01160be4002801f007a364c06f80c32b8258541e28115023226a46f89529266249b47464119807a01642fa86232a5224e40638fcb0626302a08ac03d16c62d74467823081bf022c00e882d0e0e077c090855881bb2d742d68b5681ab0c7c60640c3803e2d545ec80d507a22f82045c01d05f2001481c801f0c32362c045801f012f1864201408b8186063408c8ace810b142483c4059807a022c5f940498bf600f404b401d803e021400e80490c3214ec06e82f9000a0bac1ed87b7136620cc0f280df022a0dc41c485fb00b22e1c5c98b8b172a142452a4059807a364c0b683f30772237c87c89150be601620b6cbd516de2f745ef939f0a121bd408dc883127d0456501829105d64a6cad78c6b028e4b04af640df803e021400e80490a7603742fd82f9000a0bac1ed87b7136600f430c85cd1b262d645aa8b6116c62d349cf85090dea0ee449d8f3914aa22bc3fa820481bb00f46c98b5d17b22ff42ff83c3054d012600f8085007a06a400e82f9000a18640f28049210a512406e4049807a364c02440ddabba4f940be879d02ee051c07290c10e2e19e419494c326a20e52024c0dd01be046c02440df96b22d545a98b6116c61424548404980920f0c1e48bc081bb00f45ae8bd917fa17fc76582a6803b077c06e838705d6021401e801f05f2001430c8559027a14ec42f8d930b9a0a443138939123a037c874872f291e060c3d180f91fd206dc574909b003a53da06fce2b070e0bac1ea81952bda2b44635879b0f2a3b14a7d823881bb037404281df210a0be400285592032048206ec82507fa077c042803d0f96007c0d48559018e03742d78b63259a2f3a06ec0850ab2031c17c800501be0374aee959527ca1e743238c6502da18fc4f240dd8ab2031c06e40df810a0374b0495dc81bb00f43e586190b9a3cfa042c0852c4e03740cd82e081bb066c06f82f9000a064c04240c38522045425980dd0185066e04282f9000a06cc042861903be20ca0cac2eb0441064e08f93d2810b064c84280848327021430c801f05f200140f283d507fa4f94070946102fa57743ce8a4f200a565437e84dd065215a486982ef0336085c2e881991fa5021617c8005010a4064042801f0c3207941fe8e3a824b080c9e94085803e18640f280851c5618640d18085070e0bac00f8d930b9a0be400283d528c2217c148812504521cbc3b48183032603eca7d829b21a61fd485694f516c22a7410382a883270be4002822907aa1da4397861910be0a4400f83871b26173416d8ec521a60c9403981b529ee2b5c54e8af2824b064c12c4085834602140908158810b007ca3083fd05f200141ea8219032a007c0d181a90f960864a3083fd05f200141ea8085024a04ac0c88acf21a6429c149829b06421fd40f88215014e) (ReplayFast.packedGroup 6 0x2a645ef8c15007a2fe406785f50bc217ec50f831b172a04041df899b179d00be0c380c905f22a6430c934517be2bc46018c15076e17cc081811d172a00bc06780c10bc61794ae989d11756174c04e88cb179d030628a8a9917be287c3128ab9077e25145d58bcf10961f0c2bf83f306e21f22017c5f30a2a0edc2fd85a7113a149450f802f12760e941d383a9055622bc48c823f1152030414f85450952066a08ecc1515e214545ef885d151e17ec2ab8baa8207300c2f98c1515322f7c578803d17f2033c6c985e10bf60c6c0178b950202266c11940c98366040c064811d001d03260d9934502062a64064838113be00f409e8a55019d03260d99345020614e454c8ae317ba03245c389df01bf0c145ea85af03f903260d9810313be2a640d9810305f20324206889a819306cc54c8bd515c64d145ee885d020617d428a923b127e21b449c88c30b5e2a644f18171203e2f045ce82e50f5e037c1e3820b067e060c0c48df901f60322081c1b303a6040a064d36f19ea0324177410383660be454c8619268a040c090838107e6237c48a8169019e27444bd85d3119608f20b4c5af113a2ba40178c008243040c0d9934515322b8c9138bd717ba17cc28a8627127624fc457891910da04820b3c0c501e603841c7813e82432f5c57183e50c2e574c94b84af01322e745c38523077615240b281b7018a03cc070813f118203ec3768df9057e0b7a081c1b3268a2a6401e813d019e42740d99345153200f406780db024224f4422893f108e21b449d8919115e364c09e82f915c62f545eb8bdd0f1a0aa415181690346059c666816517822dbc0db80c50206266c1148b87096a470465693608207278c5718b9d26de040c43841b3830e064e00780ed2c4203d400782f920364ebc04c40f5832603d40dd411b943a046a0c5c7871999061e54c936882a706cc00741218bf628c435d8624823756d411489a682274d6c5da401f803e2b7a084c5fb0559041ea3e81e481bf0dd478c40d78292000a069c0ef0e2a3fe2065cd81001d02be203800e810b0c445c340498bea2eb45d582b51751010e0dc81a92c0a031c3e58e8903162f441188bce801f077c042800f17aa0c842ff81d917ba06e4182939f12723f3c06b8043173a054c5c385f517be0de408d850116dd010e007832103720c145ea85ff03b22f749cf89391f9e035c49f8847127622bc00e8bb10a1217d44f18085035e0f340658a07037e041c084818717be010c5c383bb05021bd439082a11fca1fc41748e5a80870de45ef801d176205c45eb82a902ca26d2007c04906420f0c00e85ff007a010c5d98bb70bea02bc5dd8509273e1f3c5038939170603ec7e7800f1a462eba057c04300920074042832101a602bc1dc8b828087012419083c3003a02142ff803d076e02bc0898bf317ee037c5e2815317162a2446b88df1f9e24540e0889d01f62fc45fc909d0a1e44cc3a5861323822f8c32b878109fa388c0218427096e41ea089c321010a007402483b7015e00f40908c090a12044a090c5f50642021400e8049076e02bc1e1826f0226142460a41138bea0c84042801d00920edc1e185ff140e189407d8939128a3f3c4258fc72656060c1b8837f0466054c9358a0c815f0f0c2ff8243046602bc07d93988093007404283210bfe00f40248ba5176e0c0c1db85f50e72192c6044049803a0214190811303b201245d98bbb170617d43e74049878617fc0d783b701be04845d08bc517ee2e2c544828111ae236446d88df0c263f3c45c8845122a2fe47e38049046a16bc1c081830bb623f472d87a305c62382090c5ff076e0f0c09041d98e720212089c3210786007404285ff01a6076400b8bb313ae2eec2fa8509273e281c49c893b127e041c0848fcf019624644238bbd1f8e348c39089b5030e2ebc0b28171176a3fac08987890829076619083c3010a17fc1db80df03b22f141f8817111be2fe406d832283b30edc0698321078617fc090c5f504de04062fa8c150c962eaa069d071010b02145f08321007a303400e8bbf076e2fec2fa83c30201021619083d1045a007401e808517660aec5f940858642034c00e85ff007a17d40ec8085176e2eeca91939f175e24e4402822102422e0a042c5f5064200f41db80850f223022042c3b70bea0c8404281ef0bea24e402441efaa46088412081210629021619083b72a4617d41e885ff100a02145e641d981a6007401e896f03b22edc5c183b903dd07662fa8321007a0edc0f7811f0e7a302c1e58237179207645fe41ef8bea0c841e8952304622a5c08f873d179e076460140d3864208e40698be1007a30345fd85f5003a2efc1db810184de3062069c321047200742ff820d062e034c5d08bb317ee03ae1db8abe81a70c4c00e83210bea0a24131825f17762e4c1db80eb136a034c54b92f91802140c08081ee851317d419085ff002e2ea41db8084841b0c8411c820d045b2f5418282178bea08c45ef420d8fde0c8411c801d035e00f430c828d174a2edc18189fd076e17d497c90f90a062f9c1068b8f0b1a0a0410b88d71f9e3f2c4668fc7268635cc95e82e905ce0194116420d841a0a22146c01d051a2ecc15dd49117f10a36190803d0bea0ca412f828d06220c92146c03d0c3203ac3858a93136a0aec30e8877225e132c1468d92865300f41868016864b))))) (q (q (q (ReplayFast.packedGroup 6 0x40e456b8af307a205c202dc0050e7a2bac01e80498c1a219409580488027004c06040178e16094c14595b50c69001e17c8005057a00bc30c8017001e074c0ef80ed2c42047c0f682851066406c1098085009e364c2e68ecd1f5e439c70d8e4f03d207ec0a780071d0d005e17c80c1002e075402d8aeb15d2225c56b803d0be628cc1e893311d1a1c64a9480fb03061e8c0bf405b95d22bc456b85f30231005e06082f9005e186441987fb0ffa19d4009885d15d609640b5401380b62b8a002c005002e004c01780cb174607540c4830c819700140ea800503a6032c06a80050026005c5ce83b7005e2eb41e285f30bfa5302065c0cb002e00145d481d5002e00140e98add0a2a004c5ce89990bea17cc5d082cf1745032e00b80ca8093478c25795a708a617c448f85310399005e00281d501d600140248131002e0f3c2fe801302aa05649ad8193076e2afc4f088d711be3f2c48a880b0e3255948bd8c01033a2faa0c9cbd722f617cc51c8bdc82ab03ac00282cf0ad603ac00280170bfa004c0aa83b7157e278446f8915113a45ec60041558c3227048bd815481d700140248017002604c401e80cf079e17f4084949101d605a62fa8bf88213085c5ea40eb97f22f7c285855680b752445784049800a075400281d300b6012406ac15922f600f202dc017079e00140e9804922f605c2024c0170bfa00140098ae301d62bba00bc005002e0b3c01780050026003c01e81590bf62fec57985f50a16155c806401780920014009802f03a6005c5798c0507820edc8bd85f313c2305c46f851511da2454313810913a2079a024c02f001e00f40ac85fb116200140098017076e0f0401780d50bb1005e0dc802f201d001600b8b4f0092005c02d800516a217f40ef8b55076e2afc0578b6080b705a400bc05b0092003c0ef80ed173a005c5d181331752003c25781ed1bde21045c08ba5173e2a242d681f4802f005c0ef8b9d076e003c2f98285152e2e9202dc049015e012402d800f01da077c80d802f0c3206dc2af818790661fea02dc05b009202bc0ef8005030e064c2ff800f050a30240758bb68327077c0c3800f01da077c5ec901b095e18340db95a71f5d061e0c3800f03260edc1dc81ed1705064e2ff8abf180217cc54b41878ad618644e0815597ba0a545eb413381da1c2427381b7289a2924271405b809202bc024800500b6003c076802f181a05540db405b801e03b40ef802f0266016c5df83cd001e00bc1db8c1707e2210446f8bef122a16b4204405b83be016a099c02f00b62efc017831f076e073c602405b805e2f82024c05b00922d3a04bc5af16c50126024805b0266025c1e7830716b217d41188b628267016c0b440c98bfe086202dc05b0092061c064813302b206269ad803c82670f440c49039175604cc5d041898ad6005c017830c830f012430c8187194e06242018302831301240c380c925da222c4c98ca72a3a4da481c8bf8830f0f3402486190192061c57584030079061e30c840302e32bc40998ae68193012430c84030191046e257860d18560c6206ed56517c9036e2d284db12f5016e02d80970091016e01e815901b603241e8823101ba2eac06d8ca700b64b3a06ec0db01920f4401e815904622bc2064c02f17f62eb46538af2809301245b080c902e2048408d40c982e2046c0648049030e2d3c2b5851514b2194c4c986ed122a189c9e480dc830f01240b44171809203240b48b4f147217cc5ad4169805e2d9208dc02f00922d945a7826316b103d61db89e081932b5c024c01d01ea2ea4064817102420122064c04902e2032408d80f502d214541e885ff0c4a4624503906d12721e8c38c8fcf2bbe060c07d815902ff12bc306956514164b7c2f895a7080a191448f81d128f505c608d80c90a2a29bc07a8baa82d317cc5d1411b819603d60b88049019203d4a8f811b024205a20b8c3cd01924bb4445899301ea496ca8f8c1482d317cc600411b819203d4a8f8049259e046c9ad810a82a737bc0ac411ba59e1694976888b1326547c7e78939079a17fc0e3811b09b6302208dc89d180103d607a802f182d03d606492ed1f9e24e4024821f0a2a046c07a8121a6b6056207ac5f301e9046e017923b183103d60178c0481932b7456f80c1009203245778aeb079a17fc9408993111624540e080fb01ea17cc9ad8aeb27a62cdc2048b2481eb17fc1e692811326222c0e081ff01ea4d6c57540f58b4a03ec5759181166d0326060804915de548c2b587ef079a17fc0d7802f25021c8c4c68991132a51fc45d884b03062b8494b8adb0502396c2c682c505c62b8c10e83d306de0d944ba8371050d03060178af2809303040648ba1007a05640178048819700bc5d640c9994e0324a8f8bf68193329c0178bfa81832b740178af315de098c573402f8192030401782c9002503260c380cb0183007406081530182032401780f52ba62d42064c02f17760324017811b023b2e0c56f85e11765046e0608a99007a033c064802f027a2ecc5de85f514aa0c6c1b8811b046503d60dc818681932a640178bb0818300bc0bf85ff01820014007802f002e03241e080f503da2ef45da8b830be64792081c29124763132080c5f5176503260178a99000a2ec2060c02f0026061a04ec2f305e214da017c193005e061c0648a99268a2f7c1db89df15e2) (q (ReplayFast.packedGroup 6 0xeec9d8400f800e007c5ea89cf127622bc49c891d0a1617d4098803d02b2003c00e8bb1005200145ef8109025e26741d283990e322d5400b8b8701a20214009808716de07e414f4087800a04b41a640859c8e0bda014c08500522f740438bcd003e17f40038c15244a264c48a8a2d1802032409895230241021e0648c15065600140038a8f172600745dd801f251a2dec0fc80870a222fac25791a3024a001c288801d177630541c1801f07a204c400282bd02b2042c52387ab046224844c792391122229412e4087800e04c400f8a6f02b24d6c0038131003e29bc0ac83d1003a029c6004029810e00a40038515003a07540178619106608cc3244087805202140038515003e00740988087175e2d445de87ad2a4634a40ac85f30225021e00280070a2a032c00e8131151e013c00f808702b24d6c00f80d316c62d4c5ad94cb10d5034e00f8005000e2a3c28a809707760f542fe80d318062f3c2f983392069034e003801f07a200141ea8515003a43345e380a78be616d40724097972a2e1426983511719021e017856b01aa031c3e58ead1eae0ff478782ff05fa3d4c73187f5036a3d3414e8e0a8053021400e80291762021c0ea8b50810f00740028a8f170612ec00f928d16d612bc5de801d000e007c1e881af13ae14542fe87ef026229bc35a815902a625b43068bb50e3e1c6c2f885f30b6a05dc2918a071a521bcc31b80fd0f4a12b2014c08501a607540038131012e05640538007003e001454780df26b6001c28a801d000a2a3c0278029010e2d2a014c0070a2a00740028a8f009e021c003801f07a2145400e8029159203965038d2920da3a3407d87a30e32060c0bf40df8a2a04c430c8b4d172a2d9c35a896d26b61c645c695651712174c05686d9279d029e00283db003a2a3c027838b045209cc13a82b706ba1fdc1018172812f001c28a801d000a2a3c027801f01aa025c28a808701bd025e00f800702620014946838b045209cc5b1835d247641ac2fe8005251a039c1c5822904e609d404b80731e52126c05340df96fa29bc5a540d5969a29bc5ca40d3800e00140988085005e186441987fb03ca034c66a815881a71864003813103ca00142b584af157a4d8483b8982810b007c00e8007026200f409e8159010a2ec40ea8b5114de2ef2007c02f0252003c5ea40cba332001a042c007026200f40ac813d003e03040428c1517ba29bc064c1d516c103060038131007a056409e801f003a00bc30c830903aa02bca918a6f179d02be5ac8b63012e584c5a94085800e04c401e8159027a02bc06081d5000e00f400e802f0c322f7c042816b0a72037a060c00513d208bc0ea8bdf018225fc91d40c1805e18645b78bdf06f2062c54940af800e04c401e8159027a007c05780c102062d645b18b4d127617d411883bb115e0cc2060c00507a229bc0848bf9172a4a342fa86f501a22df406488af13ed02be00283db000e04c401e8159003e0a2c0578b5516b22d8c0c285f5289e04ba057c00507a229bc0848aa917f1007e065802f003e2d948bd802f000a001c09880cb151e2e5c05783e9003a2efc1dd801f16ca0f8430c8c170a2a03040ac80d317a251d446e886d02ce06dc0b282930f0e061a069c007026203040ac802f000a007c66a8b648183001c0178c170a2a030405740cb805e007c5b280cb2019030600e80c1177d032e0178bfb000e04c401e850b003a2efc0ac80c1a13a3062057c02f201e007e0dc8007026218640f28005000e04c400f8a8f005e2e5c0578bd101820564065802f003a2efc5e882e52c0a40e460b8515000a0f541dd85ff035e18643128a07127203ec9ad84af0c1a4f4c0f385f11ce609fc46685d31add030601780e5183102be003802f0262007c0608159015e032e2f9935b180902be0038131018205640178005003e2a3c5cb9039182e145400e8bbf0776013c2ff8625015e24e449d83a51f9e22bc45f80cb20720f541c5822904e609d40de82b70fee1f143898e090332126416c86df0c510306003802f000a007c5479039182e145400e804f177e15ac60c85af247624fc49e80c1108e21145bf925728d23332065cb7f03f20a7c15080c50dda06dc3ff816523c23062060c93f108e24e47e7800507aa17fc017838b045209d40de86ad215a3cb2057c02f2072305c28a85ff0c4a24e47e7801d177e00140e081bf01f6060c02d8b7f010f07e4750405b871649aa00fc02f000e04c401e815917f617d42ff850b0c4a24e47e78d2317a22514425893f108e21b449d88bf115e00745df8005003e2e5c0278a8901a22f8402d8c17105a1fec9e6878718320a9c5bf405b805e00745df83bb01a2142c00286f5199e04fc0a1875f13ee1d6c13f80fb010e1ab45bf8719240e09f200fc1b9026218640f283db051641544f4818518a6289454386f901e23a02007d06b139d001e0028007003e003c0ef801d177a034c0e98b5117622e0c02d8285176d016e017801d02762efa00fc007003d004e5eb94911805001e0178619000e004c00781df01da588409988331082406c75b87fa8027001c017818902b20304003818902b20014017801303aa2b5c5778af315e229bc52380e5027a143c4c68ae1252e2b94457928d15b64f244208ad90dda03144fb4013800e06240098158800f001c0578007005e016c060c01303aa) (ReplayFast.packedGroup 6 0x29c05782f903ae05ea07cc1d10b2e4702057c1db0009029e04b835300fe00b4053910d205606940af83e328ca009c057800503c902be0f081b7007203e2053c60f06a60f641c693fb010e450204bc02d012e183c1a983d927f60ff4969881b059a339a04bc353072100b61a98097213e405c01691c1241a40648e0807f06a641340d48d1d07fa530c656402d812e00b4304920f20c6262c2538353202e427c354807f0c620ff40d581a927b60e440af8245007226140bc9566805b0d4c016809706a6405c053874f07fa20ca053d06306a608741b8920500ce02bc0538aea815f074c0d440a7830602bc0ca814e812f0844831820d094a07a41a9809703ae06a204bc74f02160d4c08c818306e2087405387af0682232444581090376025c03388c711b60ff41f981008213348c0844211a0c6083425281e906a608740c18371042234cc67c8d370f5e0d04464888b01ba33e46998d2303ae3112108c21106a6084c451802c842708441a994c503510846831820d094a07a41a9821d03060dc45f38bc3032a2fba106c35304ce54440d481d30f1d07a6831835308ba07441338efa83cf0ff478341798f2e05e2083c82b2abd00b606e81ff005e002481c810301fa0edc07281311b02037c06d947511ae00b4083814283b309c436c41d183a2079c0ec81e91b95082e7698ea483f703f4068838301b507d67a187531e8900e62578038834309dc13e835521a9063e004816ba6b627440ea81f502d60e440c585d305ea3c120b5c4af03aa07ec9c281a126b6174c0c7816b0e12101426f42058e0a34f40f941ff800a02d20fec005035d07ee0e980b483eb074c0d740bb8a7e02ea0f7c70f204107b6257822b09bd05d60ba8f0883d3079c2348dd883cf07440ec847f08ce37320ecc483090208420e8c2b9276a12142378f9e839f11ac09e41cd864e0bac1ca41c788aa112c2e741c3a02653f2009c01300d507062d595ac837f14ac2998180837b12ec00441bb83b603520d9c3c328a24f5a078c37b0f5a33fa04ac5c90129034e06981f901e106be01780b483474f24532419d895e18247fa824d09f9066e1e681050386516a0ccc7e3023d064e81c8008831700140c4c10301b602d41c08187805e03f2049c09310a6234409e41858932012c21b417f8fc6059a0b4c47702d102ee23c88e3201604ca002c005017505ee0028ce082ef00144bc4173800a29b20b8c005151505ae002961a82d300142904067800a019a0b3c005113105960028b5e82ab00145c8414f800a2c6a0a1c005174d04f60028518827700146a44133800a16f2097c0050b8104a6002851e824300142dd411f800a170a08ec005197104660028cf68227001469c4111800a2ffa085c0051a6104260028c42820700145ed4101800a343207ec005177103c60028cee81d7001467840e7800a301a072c0051795037e0028c1281bb001460740db800a304206ac00517d1034e0028cae81a300145bc40cb800a31c2064c0051931031e0028c968187001428e40c1800a145a05ac00515d902be0028b428153001465840a7800a34d204bc005164d025630291ce810f1efca584009800a0022042d043281e410202cc4eb2025012602480a91ee23dd43ed8fc280931e1c4988f711f761f847bb404385660b0c02189f508ee3e42021c483227900f609b8e3c807318242f8402f800a0252016c377186500a622e8090803f16c4a4f401d8c064eb200bc82b2911004e08889ea801f12bc8b240078e7a0122002c01f0bfa00740038131000a00bc0078017151e004c01c88d71f964a24063815926b6007401c88df122a235c7e583c50052144401e40298bfa189404b85f307722f1c1e58c02802700140038131002e2a3c007801f003a00a4384803911ae00b47e585110026010c9ad864302b1010e9e48bec8027001c00e801f001e00140988017151e00e4016851111be245446b8fcb078a0fa401e81590c86004c5de403d8bfa202c38c80db234a0372009c89d002500e61e29599172a351c5c1402d802e00a4ab0802d000a293c3c9851b18fe0444384800f003e17f446b88df1f96245494486270f46169401c935b0db900e6a26823b116e247a016c00f000a005c547801f003a00b45c189ed176900b60078005002e007c1e285fd076e0fc446b8fcb10161c64016861528ed00a60078005000e04c400b8a8f07d2007c00e802917762e0c28a8a410be62af483b8bb48053003c00b801f078a0edc1f888df122a0fa406582cf003e001c0148515182a4cf46004029801e0fa430c80170196189c17a89d11b25005e007801f003a001c098803d02b200e400b8bbd040a2f3a00bc01f001e001c098803d02b200e401483c5003a00145fc85f50a1629048368b950e32005a01cc3c5003a524408082308053001c098813d007a0564007801f003a0014060802d005200e4a488169133100e608e8bba80530fa41ed840d005100b600783e9019500a6017861910661fec0b593090516320a007c029001e45ec30c8029001e40e49ab8006801f00a400f8007026200f40ac800f105a1fec3fe81d50dda1c0c37b882d007a00bc01680af00b217d4021402d800a00b44168039007a00740bd827f05c21e4c56a851b13e60b6c07d8087247202143d58bbc810f2d640619277169902169a19239110a1eac05a88af17f2))) (q (ReplayFast.packedGroup 6 0x12243188097007a45141308083167e07dc418876309d247d401c89f9147e031429a804901c62c3c590816d160d03de009800b016a182404284890c62025c80b803d0c9e12c436f86e72642138c06281f703460bc47b38ae315ba05b49e88ada8027002c05a86090cfe015c04284890c62025c80b86a90872004c07b86e5022f41743ff40f780d614b48eb40138dbe4d340094097807a002c02b867f012e00243548a83010613740a68135016a00c430483a30a6a38d49c74097807a015c0418b3f012e0b34169800927a2573c0c890ee817b14d45434097801205ac049d0d7032a07d201ec03d05a2015c33f86a91dae1be429a81611c2500f604284470312024c764867f00ae449435480831dae025c08b8031007a31ac877409780ae2cfc8a2808504c2002c0c491250d523b5c27884f301261bb480b80fb0912020c0fb80b50c62025c01380bd02464aac29b877b0f0628040248f6716922be45878b21246e06c43918b070d862bba04bc0310a6a07ba049c67f00ae2cfc8a280850016062489284bb08ba091c3548a830106024c8fa80b7028e00c40eb8ca0812713cc3b580dd21ae024c04b40918b1e16541d1400b801219fc02b86a9150602140058d7f026212248a2826101062cfc0fb8091275631ac0178027017a47ec0db81d703c603dc376944505a2405c690804917be2e540d88baa8123015c04284210cfe002c59f821b0122510c9df40f7aa3606da04bcda31b4e1d546d540918d522a0c6bf8083006200f46bf84f30d8613c401c83a301ba065486b8e050272369a01ec53509e61c02005c0570016002426c84dd010602dc01881310d5219fc07b897721de429c0a7802f02c6075c279853520b21baa005c057010a122422e914504c2091c33f86a915062cfc0e4803d031a1f8c00580910011002e042817b00ae021471f800b1cee019433f86a91506368c04b914504c200f424481c9167e06343f1845d048e44948b6816f0c6625544ab892910ae04bc8e8856b0ae239749568f3282df025c02b912509b202148a2867f0d522a0c244800b02de39dc59f818d039204c41308083032a2cac0bc80e1123e434cad38ec502b215c4799417980ae19fc8e19124812f015c33f86a915062cfc0c6816f0c12025c27781948123024409b8178832b435c3aa87571e9506367218da7026e3caa0c4c08502f71084004416f89ba00220b5c76b271e037204bc4ef012d002e8a2826100ae19fc3548a83010a00f424481c908ba091c59f800b1b46369c3f18091087214e408f890f12ae18cc3a787550eae36ac6d486df05621c5a048c4bb09ba05ac6d4400ba28a098402b867f0d522a0c042803d0912072422e8247167e002c7958e3f0fc601740da8e5d23a2215442b892912ae066409786330a7215042b591251d923cc426c90d709de260a005d14504c2015c33f86a91506021401e8489039211741238b3f026e390c0da87e31c4200dc0bc84390a72047c493892d121e21cc42c8957012218cc005875702de521c722417989761374722816b8eae18cc4a988d1018100f6781803d1b39053e0af8ed682831a6c02cc05908b504b603784448043006401080aa825709cc8ca836a8087010c25380a682331414053410b84562a1c711410989ea029a080c677214103e60608177121a00049a740c381863b5487640f5985607ca069cb7103e5031e06980c680a731ec07a805317bd03d61c2837d178103ce25281d1014d03562508209014d007e0818009003e050c547815501aa037c1e285ed11ae063c30a812d095e3f2c0ac860110161c6427e40d58012007cae98142803f02d406a8067020606bc07e80f511ae3f2c07980df01b6062446d884501ba00240c78099095e4a5c4ef8159009e055408885cd0f1a16ac9278f3d0fda007c3d187f50ef6562435680a727ce526c4ea93fe81e70374a73818f02b1035608181af01fa00249a280df01b652440b58158810f12bc4118087235902fe2a893c2814f03540f180a717a502be25786090e96470477e84fd02564e32053c0d503c2029c5f780d51046277405785a5017e20547ab83df17861ff4546867507d22fb48a187af1e22033c0a08390817f0354546878713ba0f7c411860b07d2205c5f687a322862602057d26501a9029e00480a701aa005c5f540a7801218ec05380bf1711029e057863b184e0f14acc88d9115e235c45c8fcb0772029c3a780d510020fa430484af007203cc61794e71d6a054c07d840503d903ce2579077080a137c27086ed0e1e031407980e1054a09fc07c8bc32452033c10195a7031a247a07cc3db076a41541788e1703dd02fe1e2808b01a902be0eb80d4814f078406a408b90865662043c60b24562a3203fd1ad2032182c16e958324ce406a016c0a7005a418ca36835300fe029c0169063010e0744021858f0116063c886902b001e10d4219867b0ac9022e0539063010e0744016858f00860d4c03f808b221a40ac01c84351faa10ca045c35300fe022c057902e810f022c1a9807f205e03540578183043a0d4c0438bef17860dc45ab95df110e231c1a087ad17d902be4468008811700b435486a70115029e1a9807f04ce0c3c907802d229a156a04bc76b01b9021e016835300fe183c05380872b42025a053c60f00fe531405f815f0349025e016906328da418c01680f9012e) (q (ReplayFast.packedGroup 6 0x3a941b688e521261a1c0558e8b00de07b2000c07100ca3a9434380ab048e028c05080b5008201cc4a8901506da37b405b803103da0db46f68247000201b403780d9211a39ac7458ea70976057488a82af01620ed40e581a880e7091c0328ea50d0e198405590f30412082c0f6806d00de39ac745826705aa3a6c82b863880831a1c33088f311f240544ab82090a1a173429c8204805f0154032843b01aa3a7475080ab1d4a15ac01782470146026c05080b500e601d4479901506da37b405b80310c1a010203ac68703d1010629980ab00ca3a94343843b0cc223cc47c901512ae08243a7820b0eae14340338ea7211a010472981570b4613b49a64073816a019475286870cc202ac714911b1d8623cc47c81b5202a255c729820900821434846402f8156171c2b5805500ca10ec06a8ea50d0e3a7475080c31c5201a488d88f111e623ec6f69201008a01d474580f703d602d4052878f005e01cc0c081fb1cd6394c74d804102a20e4c41b832b01fe089a07bc05500ca10ec06a856b1d3a3a8475280c31c5201a4478814b1bd901d60028074818702ac2b580651d4a1a1c3ec8ded06da239484981e880ab02ac0328ea5092e362402a8e9b04fa096c06840558156125c6c484891d3e018c0328ea50d0e030c2b585c703e623dc47d887d240203dc094813504ee0b5408681a106560d4c1c48e6b22ea394c02a81bf134904d603280b31d16497c8a3832b03fa0e4a094cd891d4238a409b80b502e205343ab8ec91d4d03de05584971b12122474f806300ca3a94343856b03e623d446885c71d423b4c06e876b02523b2409c8dec818702ac24b848900ca471c00440ab80ca3a940558d8902da3a82055c0c31d3601947528ea1036e064474e8e9f223e012c3ba920300ee3aac0558e8b1d5a1f443b9824701ee116c001883d0c7a13c4933843481ef019475286890ad6162473580230676456a061c0651d4a0dc475081b703223a7474f911f0096480c03b8eab01563ab43ef8773048e09d4342898b0d523df42b58a831cd619dc1998ea70f6a1d5c48083ee80cb019474f80c31b12126c09a8ea102f23a7407b804b0b8a1b0400141358186362424d80651d3e3a840bc8e9d01ee485c9ad85d081873a84757862f00ca3a7c0ca81350d92030c24a8e9d0076018c06e8eaf03fe04dc2868e29028207b4479901503ea19943338e271d4d050675786910d1a1a547568ea91d16203c16a810d10661d341ad86e71ecd04f680a81f4827742ac09e4135823204763178eae82333abc0fe81fb23963a6a061c0651d3e065424a8e9d0e9e1b440618e2902263b0447a88d10182130c75387671d5d044e34686951d5202cc74540c38e9e06540318137026a04a4753890b0ec2424c754868d03d9019624781191b123a840dd806522b23a72032c247221e39ac24780c30232044c1348e8b023a1b3409d8ead0046227c43e833b0d2636240dd80651d3a38a48578987284e394a09dc1191b12030c247905f002a182475081bb1d3a10dc9338dfa823b04646c4869b091e24bc74e81bb1d41044e1398113131504660618e8f022715ec01c800881871a6c887848f1d4208bc0a08e2901863a3c9ae80770af63a741188119045a047488986d7236a3aac2b3866d1ca63a9c2a184c30225046611880c3045e3ab4750869b091e3f8406e81d91d56046474d87d5027508c60618e8f091e35b2061c1411c523a848878e6b091e362411881bb026e12ec74e90af229e4564729874f048e030a0a0c48f00fa050208ecea91d5a39ac07d8865046209c4135832f06d63a2c16d82c1023908c607d8ea11b1206ec09b8e9d016a1b6c6fd422f891e161c2e8422d8eca3aba032d10f1cd6019424782472316228442b82711b1204dc0dd90ed1d3a42bc729422b9292137c9a484e0845307e40aa4223838205a43af41078b92041a110c82326d5087e350937a843b23e40f6421b8ef20a3a10cc69f034d085e46880c0842712fc40e4211a11607ba106c45d0d71082622e86bc827b117409e413388ba04ca097c45d025d04a622e8128840b117420c420388ba107a0fbc45d083507d622e841c82431174090411f88ba047a0f9c45d088507b622e844083d3117421e41db88ba10fa0e8c45d0c65030622e80c0814f11ec05341cf88fa029a0e4c479014d022604480a68383144c05341bb88ee029a0dbc475014d06c624080a6835f16c405341ab88e2029a0d1c46f014d066623680a6832b11ac053419188d2029a0c6c467014d062623280a6830b118c053417b88c2029a0bcc45f014d05be24280a682db120c053416b88fe029a0b4c6b3014d03e623480f882c70f140e0414f8c1a08120a3c137039d04d601d81688247164466340f78ce20612071c9dd03f903361ed80cc812f11cc053409380ce02d2042c1df035d015e3d9856f0ada39f2024c22323160af41958609226e18c201ece750f6615c4792401385160f541da400b801200f433f86a91506002c076814c8017025c80b803d0016015c04286a901062cfc33f80b50c12004c9c78439009213f42f786e100d60bcc25b80310126415c1b082792aaa086a049c2f30cfe015c21c8e2f2a5e187410d903306be5552024c76b01262bba009c00b016a182404284890c62025c07b801310463892009c6a90cfe03dc0358013001602d43048057010a) (ReplayFast.packedGroup 6 0xc6c480011d461ab4015824724be096c8188e9b1d5a47240b98e9e805700ac4ab803f005d00ae015804d000636240008ea302de002421086ad0d7e074432f865d1d563a9c252809109ae3a844c184ef0415013600180010d5a1a243428e8b1d5a00b413e9030807f000c6c48037006a043c729402f9226215c00484bb000636240008ea302de1ab4014805d1c5200bc0318e9e805f13cc06c402b8d5a000c0008042800703fc001848d1d3e1264752868700560004751802f1d361f8c026402f807e39ac07f8003091a3a7c24c8ea50d0e00ac75080011d4600b40048e8b097601bc01781f301623abc47b8eab125204bc3eb8ead06ae437a01fc0ff0006123474f84991d4a1a1c025802b1d420004751806d107602c475788f71d5624a409985390fea559c75384bb0eae05da001cea101fe00047518e9d000600fc2498ea51d5e1f8c33087dd0fae3a6c7558ead229a3a2c34487f51d4e130c3ab80a1048e082410b895281430004751800301fe00fc2498ea50fba3aac75787e31d3600ac74e80bb239a394a01fc0031d3e000407f849d007e000475186910d1a1a547568ea91d1609ac8a68e9b0fc23aac3948eae807f00fc039d01b0011010629f85be807f3a7c03988f712523a7401580ff00023a8c2df853f0265000e74e802b01fe0004751803f1bda010474f8003009b01cc02688f680e700ac0f480fe8007000407f8e9d007e37b4020849d1d3e1a54745826b2432044cae38002808303fc02084470005010603480ff09263a94039804080d301dc8c84041805603fc0008ea3048e42240268954807f3a74060802b1d4203fc0008ea3007e13140348e2900e2010429f8e53233a091c05084931d4a0db480a895103a2298c10540a19d3a03040348e2900e2000475180ff005600fc75084c5008214fc729919d048e3a7c24e8e5904d63a6c745806f0d2a07cc47d9201228e476449b832b057a258c735404180820482034cea1098a031401580ff01f63b0c03480a1000503060158ea101fe04c406b8149029638a46f684c500d202862238e9e80d301a409d81da809b24a4097402b8ad6035c0154047823e010680581f680570284000802b1d36030c0238e6b005a3a2c2b580030182013474f868f0081028606180471cd603fc0158e9b0ad6000c2468e9f014245a2026c0c30ad6000c75080ff1d3a01346f680c11d3e124c27980f91d4903060158e9b01fe000421d8e590231013606180471cd600ac74d856b000601c40008ea3009a553c729824704e247bc752404781fe0004751856f1d3e124c752848d1d3a19840158e9b243e453474586890ad63a8400184f3041608344a988d1037a0302015c56b000601c475080ff00023a8c08e8e9f092612342798ea51d3a3aa410587e302fe1a0c0158e531bda011c05b803102b63b5a08ec0ff00023a8c2b6856f1d5a39ac08e824702520d8c0328e8b114201bc34a821c82530004751856f1cd615ac8b48002823b0004751856f1cd615ac001878f0fe504660008ea30ad615bc08c80a180023a8c2b6856f01423ab208cd5031cd503fe0008ea301fe3a7c0c68ea0821b1a5409640ff9d420004751809702d63a749ae8ea481f3082c01540c38ad6000475181af01863a9475780f90fae1f743f18ead1d563a6c8ee8e8b1d8a002425d8ea101fe3a7c037802e81ff1234076c7f51ca90366750820b0181030e0008ea3035e16ac2b580c301da124c24c8e9f0ada15bc7568e6b0d3204440868e9b0fc23aac7578779215a19bc762806b10223f12061c0011d4606bc2b5800901863ab490f856d0fa639ac74f8eab091619bc3048e55095e00e4845858302be1fcc71140c380023a8c0d78009097616ac34c80c31cd615bc74f84930916362474e805f007607dc47788590052091c72a80d922fd030e34c80011d4600242b580c31d561f8474d83570f9a1dfc01c40c38ad6000406140ed81f2000475181af0b5615ac0888009084203fc34c81191cd6043474d818b0fc23aac75790ad207e20a41b180ec823300047518009097606bc2d5811108423a746c4803b03ee23bc42c805f0052091c08c410da3da0d5caf9856081ff000475180090b5604440d78ead0fa63abc75587f5279103e66c480011d4606bc2d5856b1d4a1f5c3ee87e31d5a3aac74d91dd1d1609dc92f806100122dd403a84211d3903de499925e81b3000475180a70d961d3c750803b0182243448890151252452c0fb8eab0a7216ac06c808e81db09cc74a40b18d0e1f74058406586560d8c03240d9825e15ac061d265215902c60978e3703e502ae09789252126076a047c779011d028e29e914b2016047a050c3571cd5026e0b98eac811f07f43d040758076198465d800910a212ec09e4065a28e3a2a02ac6df0431000608e8000805f3b4c0bb400180aa3a7405580011d3e12446c4803b00ca3a94750802f12a240540de908c80e71a0c020c4f31d5100be020802f00023a7c0328ea500aa3a743308ea1015613cc7698ea90d060822020ce290156019475280551d3a000474f84911b1200bc75081bd011d00be05580011d3e12446c48ea100ca3a94123925f04b63a6c0178e29026e02d40a680ed001100be8d090e31bed000602a8e9d1d42019421d80d5005e000c00080410fb237b2020c00100ca3a94262804101663b4c07c404180ca)))) (q (q (ReplayFast.packedGroup 6 0x1242f84031801247d4ac18e55095e182c9b28745125e436403d807124ce410413b925f0061012600481d7010e12bc650860b0a6e422c5464047895e3284a90860b0efe15f429b85cb24ce02fc36084e126ca13cc40a848701a901069b5800880631b645be8b7b00622b6201fcbcd16c230248518c008077423c73f403781be270c00ec01d172e00d694b8008803b037c004801d002e305a00ec01d006e2bca00ec03517c2002425780df0c1200745d683b9078604c460c959911ae23747e7891d10da211c01d80cf0366180c9e28d2301f6060c5e884fd1c0e10ec83b8039180a148c2d585750f460274066403b81be3064004860900761d243a184af0c8a07c4845834b03de252a01dc4af0c1213f4ab280fb0382088c8c3813e803b00d45f083b9078606e406f8009057a00dc57981050c1212bcacc801d11ae033c45c90f10e32054c9b29565080a406a01bc1e101bd00d60f180de806307040b48fb4805f034407e800902aa092c016c1f9000100ae37c8039017a3bf2014c4dd0ece010a011c7f50c69000e9c780088003000475180031b1200fc01180031b12000402f80611cd63a2c014802d1d3500a60018d8900c23a2c0318e9f0d52017c735802b00023a8c3f087db1d56416c75640238056030c0018d8900023a8c0178ea500623ab43e98eaf1d56008c00480291d3a122c21284211d3e458407388fb10b200d412387292ac900a6011802b0186039c208800100065262011c02b00023a8c0188ead0186000c6c480290a7204cc492909322c2008a014c03700473a7c00480031b1200bc752848b1d3a00ec34d80011d4600ac0188ead0fa63aac3ed8e9b09760104123826900523a2c428884f0d2640547ee81f70046462c29f8e6b0656394c0ab8081034a077494540419d5e4cec72a403780023a8c01580311d5a1f4c7558eaf005e3a940018d890876458400488fb10b2127c2128035048e1ca477e403580023a8c01580311d5a1f4c75587db1d36030c0018d8900524ccc01b81311ca6056418e90dd0b3d00c60178ea50056030c01880350da22ddc08380d0806b00240178ea50d32000401a867108421b5402380411d561de40d387a1096249940f784e328720e240da8e688083010474f8009005e3a9401a86710842011c01580c300621a6436a80011d461f8474d826903b63a2c47d86952402012477e40478056023c0888eab0f1a07f407e4035800600d4020c031005e3a9434c802b0186000c6c480011d46122c74e803b225200a475588550cde1de4494806b026614e429f808f0f42394c932831d215a50e42cb81070b2604ac374915c8063091c0188e9f001212ec0178ea50056030c0208671232a3a843a781db042e23d2020c003006b000424f4031805e3a9401580c3000636240008ea309163a740188eab229614f44758929026500c60178ea500023a540189265020e42b2018c02f1d4a1a643bc866f00d6000c6c4848b1d3a00ec01580c300023a8c04785390266249c80a82030cca1bdc753402f8056000c0008ea30d5a1f8c3eb8e9b1d5a00bc02e802b00023a8c3eb8ead005e1a943ee8eab0ef2000c6c4800900ea3a7433d8d170842023c258859324ca1f1a017c0010d5a000c079402b800636240178e9b00563a9413e825b16f900ae018800900023a8c0018d8901b600ac24586091d3a18c405180ed1d5500ae0008ea3000636240158e6b00be3a7c2b780aa8063000c6c48001007e3a8a017c0031b120004751803f005639ac0188e530006362401b802f1d3e017c0008ea3006a1a6c2458e9d1d4214fc08f8047125a130c42c8ea70052091c99d8eae806b000c6c480311ca600dc0178e9f005639ac02f80011d463a940b38e9d1d4200d490f805d0052215442b892912ae047c0e885410eae082c75580551d4d00d60018d890062394c01b802f1d3e00ac735805f00023a8c0978925125a21e442c9175008200a2018c003005e3a7c0188ea1009a0174752800100864554755865f1b123a8c0b7802b1cd60024032812f0ad600d442b895703a21afc10586891d5e47fc74540358006362402f8029006a043a032c0031b120004751816f005639ac02f892d121e21644ab802903a200d43ab8ded09ba3a9a02ec24701ed01360018d8900023a8c0188ea502de00ac735805f243e04bc4968859036a37b401a8139011901061958247053500c60008ea30006362401f802f1d3e000c6c480011d46122c74e8ea10076028c755866f008214e40184041863a000c6c4802b1cd6017c0008ea30f421de490f812f125a21640468139021d00be0018d89005639ac02f80011d46068c2b78173025e3ab4492909303e61a1c34a8ea51d160d5413480db18160e5430383fd0c6100ae015807300023a8c0018d8900563a74053803b005e00c608f8927202a06f40fb402f80020104751402b800636240008ea3007e00ac0018d891d4204e409b8ded1c52014405b80790062057c004803901b500ae0018d8900563a942458e9f1d4200bc0008ea3001205cc99984bb1d5a213c42988551fba23444948065028e04bc8b58e28805f000c6c480011d4600bc01fc1b11d4100be123802b1d4a000c6c4848b1d3e00bc745824f1d3600fc7568357072a078c06d403f8006362400081731d4500be0158ea509163a7c0018d8900023a8c818809a8057) (q (ReplayFast.packedGroup 6 0x9605480ed008e02b4012805f01da02a402380ad01ce00960548013005e011c056869b0dae01340be95c8802700bc07680a9008e02b405580d50102262c009805500a60bac86d85531dae346c5958ad88027004c0548047015a03b404080d5015605f4012803f0d4a46ac02c809e807f02a402380ed002600bc05580ad00ca02246d740258152011c05680ed010205f49f280d5011e13a491585f100b64d2405f800880270e540548047015a03b4040808f005e02ac80c83df004a50dc37d873f00264f940be805b007e083c4a040898142022401b8b7d0f562dda050caeb06b200da01fc0a1007d03b6071800881b303d406c80ed032a377a07acfb51f4206ac6eb40ed83220362026c875009903ae0658f8703223e6a074c1851f41039e073817903763682073cd9f032a3c4a028c05123b63dcc05f916c81cb15ec01c40e38aa200e206fd1f50072014421b86410c7a4f7429b40dd8d3602d4257933b22b2137a06ccfa702da373a04bc39719be0e52048c697190d020643a839700a901f629785ce80b301f402c407b812e01ea031c063008a018c36080c680db02d4048806d23c5018e031808100c603646df81791b95036e3d5803681b3018c0ca81bb1f05035e7ff937c812f025c0b580d6812f03640c680971f0903667c5817b1f3d035e03d819903923e02068c27b001609f203dc07b1f123e0c0c88f9080f701ec7ce81851f5501ee0bc81b71f45001e03d8006805700ac00340af815e001a043c087000d00e601c8006812b025400340cd833a001a00bc017000d032ea4a800681933bf400340c79fea001a062d329000d030e52d80068183529c00340bd951a001a05dd173000d02e69328006816f4e3c00340b5a35a001a058c607000d02ae2e280068153172c00340a78b92001a051c609000d02863058006813b208c003409b83ae001a049c631000d02463168006811f18ac003401f848e007a03ac7ab00e902360a5804280f314d47164073822a49d2033c007203605147fa406580ca019c6ea81b71bb9019e0e781bb1f6501967cc8dc502da3e3202bc4af0d8203a402287f92035013e3879318808f0784003402f8c5e001a016c0071fea0022011c1e3000f001c0ff401f8086252492f401d895e183407a40138f3e086a003c00700e60592003c009002636049d3800501be002430281b9002604c4003870d0286046c0aa81050171004e06e801f000a063c0b280670026547c412801c80270374004801f000a036c0c380670286004c52b874b23820394ab2807f06ee05a40f3401f82060fa4098801f19f9004e09880931066078c09880130326024a009c13103aa20bc01782bd005a01e441781d502ca00bc00980fb105e07f4412802303f6091c06f80db008e55140724023905e07f4027800107fa0754098802f057a00b43fa86ed002620b406e8f0d0cd2008c038835d14fa029402b8ed902ea12642498eff233e239c780405785aa09acaa8402383aa20bc098802f057a00b43fa83fd1e1a07f4027800107aa004c07d882d01ba209403282d50596015c66d80fd0602008a032c0010cd209cc76c948d00ca031c06592372a8a1c6c3c5871f129900be0ea882f104a20b401780dc802704c4417882d03aa023400980dd104a0594a8f80de811b20bc0fe87f5000a03f406d800926b64f4c08885d305ea1e3479e402f81be00bc0b2408b82de05ac6d140859b4e3cac0d88f36810306c40c680971b7501fe3fb871280f717248d640798532002438a815480eb18041e28fc9251101ce0ea81d3003e0792037c67300b501b63fb8d6480af034411480fc807b015c01e4065815203240fc80ea80bf017c78a406380c63e246de81a31f01018e03180a703123e72031cdc902f63742030c58122c5017e6d181891e3901763368e5480b707341cb404d809a36e47b6819502da3d948ac8f7880ab016c02a81bb036e36da02dcf591b66073c7b440559b6205b47ae404d9b723d7c0dd8f6c809301240bc81951b8d01266e781bb1f0d00fe109881a805b0794009c143002607f407e87fd007e055441281fd009e05940168047803a4a34068403f8ffa20940fe80fd02aa0f540b283bb0047007406d90cd01c9004e0f281430ffa1ffc55b828b03fa0f5400980230efa52bc54393a100d500c678d8f27031236ba001c00516aa2d8c56b8047001a00fc0b481c100061c643ae8971109605940048221169a2d8cacc83f3077a0e040718b50800700c407d800302c900fe01880fb02ca182c00484af1fea1124411803e80630594024882324ca00c47244049a5d60592023c1650012228c41382010062522a002c035000900bea8f8142800b077c004903903c6039c00281d502ca02d404280fd001a036c00484af0506039454c80df2ada547c07d814300b600ba002c1e3001a001454c80b501be011c0a1951f03aa0592023c0091532037c0fe84af03aa4a5c0d48165251a00ba006c0dd008e2f7400683c500124a5c0eb8b9301162d82006c009095e03743048037104600341128745007f1ff410887fa801b002406e8037001a00e493285a5010e1e8c2be81d7007d00364119395035a003437d404783c60372018c0092a4212bc018804d0d8201fc04c80470092089452d90130a6249d4716866d01a9013600484af0c160132018c009095e182c018804d8b92) (ReplayFast.packedGroup 6 0x2e2034c7231f9622e4a738807058e01743d180fb014e4842002c00100d618a4258848d084a138c070800500ba2adc02680d10e322d9c5a5806916d1011e05188b2802f005c0404003808e000a036c017021500460e0801080d3066c0084067802e0332032c04702a50186023819e80bf2cac008405d808e033a02dc0a320ed0166051940880af028c915405581460bb2029c04719410146a8f8010809b011c05193648093005c89a4045802e453a020c0a3211500fe023895a80770414008400d802e0032018c0a3013212bc02487c32b4e14c426680c4804b008c5ef40118022002200dc01d003601ac22480c88023009400880b8805312bc72a80a3022d009e05a8841279210843fa8264804b00dc04d8025008a0f1405d88d72b324a5c0238ada804b011c56b4011808e0044013804700222ba4051802524ce005c04080ab007e00c2012c01700520092013c0a915d1005602385cf095e02648098aa50a6202bc16b8ced002a4362008c4af004e14e42e791310021009e04d8027008e00bc022804115ae00dc05d826d15b5009e04d8539004d003e0239521089643640074027808e028c053802f2032026401d92ab004e32840b0815b226645f49df8297102a0ed201dc047014e00bc04c804b286e00ea025c1a9024650da024c0a3000e029c25793d32aca111c04d95a72a9a035a022c04700462b8a019c007001500c60178108805700ac06340218c02058a00ac0150a62029c47f8021005e3b8406c4021814e032406a8697095e137c06a814f190d005e00b8008803f0f4404a401d8a6a00e200dc07901310046017800b8022006c0108009008e002c00880770099006e02380110016006c03b804d0011006e004801980da00243fb80528023011c004800b00961fe402b400b816a002c35680d9002200246eb81b71b8e1ab40194011839e05b47c78009002203942e7401180c2499a005c00b1bbe02d473f80090022321c00c8dcf0062018400d40198016377c73f80090022321c6eb843b003e011402440118d3a1a6c34c80011b36373c02f833b0ae60042005c0b51cfe00647da801d215e399c00480311f4201447db800b0d3a00048838ef6801700c4497801f0162030c069800b0b45014600480311f421a6403f801f008b02c406987fc80631a6c028806100b245f200ec01d0169006605a80450032007601880610102002400dc69b1caa12bc3b0801d0035006605a867100120064029c0c90072024403789428033002403080810032014603080810ec201448fa4045801206ec02a80b5006700cc07185ce8067039406c40198eda01cc26b83a30032005421781c2805302440644025808e008401780d90096015c0044021804a01ea00fc009003e011c21d80a31c0e01c4430804b00a5007e21d801f0012028c8f184af0ec2138c72a830b1dc1007e21d80f30b9e03b406a4011821a451a005cee124dd0016058844f0b31000600582470022456400284890002008468d842524be007c6fa8ff680273ca410a8f32800b002c00884af0146091c01480052026004a014c2470022002c010808b0109008603b920880170044123901b00d20084005802f0085008612380110d360082008c2470192004472a91a700510046005802f018e091c0088149009654fa008c0c90016091c0798765024d002e12380b5000a0004257800b019200cc2e78011234e00a40808064802302d412380050066173c00580c7000247d472a87d900463b848208917002209441cb80390afa025c0da8eb28067002c06380b50002091c01991f51caa1f6424a82fa806702d400580c90002091c8d38029092e0bea014c0c720361f6406a400b816a091c00281c7095e002c014848900b500a605a8247000a071c000901b011e5362005c00b016a0004123878f0072019c24782fa801702d41238005038e0004257800b0032003c8c880ef04565052007d01b091223fa005c247000a071c25780a313e2406c24480130386003a000c247016600a4000800b084a108c8d08347007202cc8d08df707b61aa404182490a6a384a014c2470166002c6fb80a10111002e12380b301061aa4010901b005212bc809898b0922002c017803280534644021402181ba39bc6b3805c8003091c059800122b2091c00080b30d52395480d866d007239b43368021016646846fb83db0106028c0498029232a247c0af816106d10086059808309264824010901b13e202b2000c247001602cc04180012412406c02280a50166020c904901b008a486c046400b8166002c0474001813e000412a82571b4d027e04f80008167031c05980c881434d6c202409f9c1e3672045c08b1b4a05b4794408f9caa4d2480d40899316031c16a80c881031a6c643407d808e0562037c5310a5a173a033c53300f90196058925f2092410202fcfa91f6e06546f0401381be0e8c93a8013003200540e1405b838600e202bc861018d01566e3816d1f35014e033804c807f01dc9098057016d009601f8024809b379c80d4025805e0092009c4d71ddd0046002801323e2004401780d8802316249bd821f002218f405b843700321fca009c047002500fe01780eb02f206dc7d34025819603a47da4013a0e6001406a85890b9d001600980ab0009004e01780ed0152011c0568031004a0e5c0be801301521a6c737911300dd))) (q (q (ReplayFast.packedGroup 4 0x13c01b83d1148e1eac4c78991202222ec0058b87001e2e7401d872321e1003e0028009004600ac02d843b032e2f5a005c005148e265442583d10c06524400c83f30bda01445c2837117022d9c2188b82800f06e4003807d0182002400590190132012c73f800f018e3c9c029857325563d5a007c0b501821244007805e801700240dc800a8023001400681690022002400b8f2a803303c40024017802e0062002c09b000a2d8a009c28100d10016004800d095e00e400d800b005e0014013935b00b2016c0148065149e0044036803f03de004c3528206800b002400d800b003a001400fc01f006d007601784052036018c030801700850016004802507d2006c01c9297095e013c8d1801d1caa1ffc023804100aa14dc002802b156e11246834005a3ea3954257800100a601340638941089201141da800507ce0e245be401d801212bc8d1804f004a0fa402e86030036002c0178039252e0004018801d0efe00cc033803f009203ec01e804d036638e480d83b906e2168402280d118cd00ce25791a30056112c1244031809e00e4036803103dd002e01c84af0ff61ff405a86750082015c3d0806d03de42dca30800b006600c622485370056014a00dc039095e027405e8015010e02e43fe86750082173c37e801b0a6d0056018935b002a) (ReplayFast.packedGroup 2 0xee45a88b5b27822d32005c00b00020034acc8009252e2d32005c00b001b0f1401b400b91ae3f2c4038036800f001c0e2802c800f00040119153001a00245aa91a3078a4a5c0928b4d169e17b400988d6800300440dc8009000201f400a801e80030014011800d002200d40038009095e468c0008603013a)) (q (ReplayFast.packedGroup 1 0x111c003400d8046001402e801100161e8c0624005800a036c005c00100462d54000800500161c640048037095e0324008843b2a862d7403a94910042) (ReplayFast.packedGroup 0 0x26c00080050012005400140058046002c3d18011000a01740538037001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42864 : (runProg 6 (evenMask 217) (s42864,get4 s42864 0) p42864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s42864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R (R Z4099 u12 12) u76 76),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5038 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3430,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4510,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5378,Z1836,Z1836⟩,⟨Z2575,Z7346,Z2575,Z2575⟩⟩,⟨⟨Z305,Z3668,Z305,Z305⟩,⟨Z1325,Z4790,Z1325,Z1325⟩,⟨(R u103 Z2029 103),(R Z5695 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,(R (R Z7634 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z509 u76 76),Z3864,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1426,(R (R Z4952 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2220,(R (R Z6736 u24 24) u88 88),Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R Z7733 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3292 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4190,Z958,Z958⟩,⟨Z1749,Z5204,Z1749,Z1749⟩,⟨(R Z2457 u16 16),(R (R Z7041 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z183,Z3505,Z183,Z183⟩,⟨(R Z1117 u24 24),Z4594,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1867 u104 104),Z5449,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2613 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3722,Z340,Z340⟩,⟨(R Z1354 u94 94),(R Z4856 u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2056,Z5743,Z2056,Z2056⟩,⟨Z2794,(R (R Z7654 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z557,Z3984,Z557,Z557⟩,⟨(R u29 Z1472 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,(R (R Z6820 u24 24) u88 88),Z2240,Z2240⟩,⟨(R Z2996 u124 124),(R (R Z7775 u64 64) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z4236,Z985,Z985⟩,⟨(R Z1788 u39 39),Z5271,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3566,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z4673,Z1167,Z1167⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨Z2653,(R Z7530 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3762,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,(R Z4895 u124 124),Z1384,Z1384⟩,⟨Z2152,Z5803,Z2152,Z2152⟩,⟨Z2828,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4056 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2267 u12 12),Z6842,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3043,(R Z7832 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z4343,Z1017,Z1017⟩,⟨Z1820,Z5309,Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R (R Z7235 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3619,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1200,(R (R Z4739 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R Z1972 u104 104) u110 110),Z5612,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2713 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3821,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z4933 u12 12) u76 76),Z1404,Z1404⟩,⟨(R Z2183 u110 110),(R Z5867 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2867,(R Z7697 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4076 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2303 45),(R Z6883 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,(R (R Z4103 u12 12) u76 76),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5043 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6979 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z160,Z3464,Z160,Z160⟩,⟨Z1065,Z4552,Z1065,Z1065⟩,⟨Z1846,Z5384,Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R Z7397 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,Z3679,Z317,Z317⟩,⟨Z1330,Z4812,Z1330,Z1330⟩,⟨Z2044,Z5701,Z2044,Z2044⟩,⟨(R u126 Z2774 126),(R (R Z7638 u24 24) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z528,Z3880,Z528,Z528⟩,⟨Z1441,(R (R Z4956 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2224,(R (R Z6794 u24 24) u88 88),Z2224,Z2224⟩,⟨Z2949,(R Z7741 u104 104),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3299,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4200,Z967,Z967⟩,⟨Z1753,Z5213,Z1753,Z1753⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7083 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3521,Z190,Z190⟩,⟨(R Z1121 u24 24),Z4604,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,(R Z5496 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3729,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u94 94),Z4864,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2107,Z5757,Z2107,Z2107⟩,⟨(R Z2810 u39 39),(R (R (R Z7660 u24 24) u88 88) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3999,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2244,(R (R Z6824 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3004,(R Z7796 u64 64),Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z4252,Z991,Z991⟩,⟨(R u103 Z1797 103),Z5279,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2512 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z251,Z3578,Z251,Z251⟩,⟨(R Z1173 u24 24),Z4690,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,Z5554,Z1940,Z1940⟩,⟨Z2664,Z7546,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z384 80),Z3769,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1389,(R Z4902 u124 124),Z1389,Z1389⟩,⟨Z2159,(R Z5808 u124 124),Z2159,Z2159⟩,⟨(R u103 Z2832 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4061 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2273,(R Z6848 u104 104),Z2273,Z2273⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1024,(R Z4360 u124 124),Z1024,Z1024⟩,⟨Z1824,Z5328,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7307,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z3635,Z286,Z286⟩,⟨(R u29 Z1261 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2015 103),Z5638,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2726 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z479,Z3827,Z479,Z479⟩,⟨Z1409,(R (R Z4938 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2188 u110 110),(R (R Z6053 u24 24) u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2887 u104 104),(R Z7706 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4080 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5016 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2312 45),Z6918,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3243,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R (R Z4108 u12 12) u76 76),Z928,Z928⟩,⟨Z1712,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2421 109),(R Z6991 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3489,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1082 93),Z4564,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z5405 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z7494,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3692,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1337,Z4825,Z1337,Z1337⟩,⟨Z2048,Z5720,Z2048,Z2048⟩,⟨(R u126 Z2778 126),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z536 u12 12),Z3884,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4961 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2231,(R Z6805 u64 64),Z2231,Z2231⟩,⟨(R Z2972 u62 62),Z7748,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z4210,Z971,Z971⟩,⟨Z1759,Z5229,Z1759,Z1759⟩,⟨(R (R Z2482 u104 104) u110 110),Z7088,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z4612 u124 124),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5502,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2639,Z7515,Z2639,Z2639⟩⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨Z1369,Z4872,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4015,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2250,Z6829,Z2250,Z2250⟩,⟨Z3018,(R (R Z7802 u64 64) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,Z4286,Z998,Z998⟩,⟨Z1801,Z5298,Z1801,Z1801⟩,⟨(R u113 Z2516 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3595,Z263,Z263⟩,⟨Z1191,(R Z4700 u124 124),Z1191,Z1191⟩,⟨Z1948,Z5577,Z1948,Z1948⟩,⟨Z2673,(R Z7556 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z4924 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2164,Z5849,Z2164,Z2164⟩,⟨Z2841,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4066 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1569 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6856 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z4384,Z1035,Z1035⟩,⟨Z1828,Z5347,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3642,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1292 93),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2021 103),Z5646,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2746,(R Z7587 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3832,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1413,(R (R Z4942 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2199,(R (R Z6485 u24 24) u88 88),Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u104 104),Z7715,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4084 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5022 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z6949,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3259 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z4117 u12 12) u76 76),Z933,Z933⟩,⟨Z1733,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1733,Z1733⟩,⟨Z2435,Z7019,Z2435,Z2435⟩⟩,⟨⟨Z174,Z3498,Z174,Z174⟩,⟨Z1095,(R Z4579 u124 124),Z1095,Z1095⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z7500 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3708,Z332,Z332⟩,⟨Z1347,Z4840,Z1347,Z1347⟩,⟨(R Z2052 u39 39),Z5733,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2787,(R (R Z7646 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z551,(R (R Z3974 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,Z6812,Z2236,Z2236⟩,⟨(R u126 Z2989 126),Z7757,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,Z4220,Z981,Z981⟩,⟨Z1763,Z5252,Z1763,Z1763⟩,⟨(R u49 Z2499 49),Z7093,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),Z4655,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1917 109),Z5527,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2649,Z7524,Z2649,Z2649⟩⟩,⟨⟨Z366,Z3758,Z366,Z366⟩,⟨Z1376,Z4885,Z1376,Z1376⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨(R u103 Z2821 103),(R (R Z7668 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z724,(R Z4040 u124 124),Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2259,(R Z6838 u64 64),Z2259,Z2259⟩,⟨Z3037,Z7820,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z87,Z3359,Z87,Z87⟩,⟨Z1005,Z4316,Z1005,Z1005⟩,⟨Z1811,Z5303,Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3615,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1196 u88 88),(R (R Z4735 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨(R Z2679 u124 124),(R (R Z7567 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z4928 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2176,Z5859,Z2176,Z2176⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7689 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4070 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1583 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2299 45),Z6863,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,Z4455,Z1039,Z1039⟩,⟨Z1832,Z5363,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3649,Z296,Z296⟩,⟨Z1307,(R Z4781 u124 124),Z1307,Z1307⟩,⟨(R (R u103 Z2025 103) u104 104),Z5668,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2763,Z7612,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z502 78),Z3857,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1418,(R (R Z4947 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2212,Z6541,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R Z7722 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z894,(R (R Z4094 u12 12) u76 76),Z894,Z894⟩,⟨Z1639,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1639,Z1639⟩,⟨Z2382,Z6955,Z2382,Z2382⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z920,(R (R Z4100 u12 12) u76 76),Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),Z4520,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,(R Z5379 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7351,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z306,Z3671,Z306,Z306⟩,⟨Z1327,Z4795,Z1327,Z1327⟩,⟨Z2041,Z5697,Z2041,Z2041⟩,⟨(R u126 Z2771 126),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1428,(R (R Z4953 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2221,Z6737,Z2221,Z2221⟩,⟨(R u113 Z2939 113),Z7734,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3293 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,Z4194,Z959,Z959⟩,⟨Z1750,Z5207,Z1750,Z1750⟩,⟨(R (R Z2458 u16 16) u64 64),Z7054,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3506,Z186,Z186⟩,⟨(R Z1118 u24 24),Z4595,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1868,Z5464,Z1868,Z1868⟩,⟨(R u113 Z2614 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3724,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1355 u94 94),Z4859,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2083,(R Z5744 u124 124),Z2083,Z2083⟩,⟨Z2796,(R (R Z7657 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z558,Z3986,Z558,Z558⟩,⟨(R u29 Z1473 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2241,Z2241⟩,⟨Z2999,Z7776,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z4239,Z986,Z986⟩,⟨Z1789,Z5272,Z1789,Z1789⟩,⟨(R u113 Z2509 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3572,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1169 u24 24),Z4675,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5542,Z1936,Z1936⟩,⟨Z2654,Z7532,Z2654,Z2654⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3763,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,Z4897,Z1385,Z1385⟩,⟨Z2156,(R Z5804 u124 124),Z2156,Z2156⟩,⟨(R u103 Z2829 103),(R (R Z7673 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z750,(R (R Z4058 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1556 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2268 u12 12),Z6845,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3044,Z7840,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z4352,Z1018,Z1018⟩,⟨Z1821,Z5321,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R (R Z7236 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3620,Z283,Z283⟩,⟨Z1254,(R (R Z4740 u12 12) u76 76),Z1254,Z1254⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5614 u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u113 Z2714 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3823,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1406,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1406,Z1406⟩,⟨(R Z2184 u110 110),Z5991,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2868,Z7698,Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4077 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2304 45),Z6887,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3235 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R Z4104 u12 12) u76 76),Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),(R (R Z6980 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3465,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5385,Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3689,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1333,Z4814,Z1333,Z1333⟩,⟨Z2045,Z5708,Z2045,Z2045⟩,⟨(R u126 Z2775 126),(R (R Z7639 u24 24) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,⟨Z1444,(R (R Z4957 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2225,Z6795,Z2225,Z2225⟩,⟨Z2950,(R Z7742 u104 104),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3304 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,Z4203,Z968,Z968⟩,⟨Z1754,Z5217,Z1754,Z1754⟩,⟨(R u80 Z2468 80),Z7084,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z191 u76 76),Z3525,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1127,Z4607,Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z5498,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2626,(R (R Z7509 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z345 103),Z3730,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R Z4865 u124 124),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R Z5758 u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2813 u39 39),(R (R (R Z7661 u24 24) u88 88) u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z562 u76 76),Z4004,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2245,(R (R Z6825 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3005,(R Z7797 u104 104),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z4266,Z992,Z992⟩,⟨(R u103 Z1798 103),Z5280,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2513 113),(R Z7120 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z257,Z3579,Z257,Z257⟩,⟨Z1186,Z4692,Z1186,Z1186⟩,⟨Z1943,Z5572,Z1943,Z1943⟩,⟨Z2666,Z7550,Z2666,Z2666⟩⟩,⟨⟨(R u80 Z390 80),Z3773,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1390,(R (R Z4921 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2160,Z5810,Z2160,Z2160⟩,⟨(R u103 Z2833 103),(R (R Z7678 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4062 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2279,Z6849,Z2279,Z2279⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z4366,Z1025,Z1025⟩,⟨Z1825,Z5335,Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3637,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1281 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5642,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2731 u125 125),(R Z7580 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3828,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1410,(R (R Z4939 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2189,(R (R Z6449 u24 24) u88 88),Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7710 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4081 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5017 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2318 109),Z6946,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R (R (R Z4110 u12 12) u76 76) u124 124),Z930,Z930⟩,⟨Z1723,(R (R Z5050 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6994,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3493,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5407,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z7495,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3694,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1341,Z4826,Z1341,Z1341⟩,⟨Z2049,Z5721,Z2049,Z2049⟩,⟨Z2779,(R (R Z7643 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z537 u12 12),Z3885,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4962 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2232,(R (R Z6806 u24 24) u88 88),Z2232,Z2232⟩,⟨(R u126 Z2978 126),Z7749,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z35,Z35⟩,⟨Z972,Z4212,Z972,Z972⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z7089,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3531,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4620,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2645,Z7516,Z2645,Z2645⟩⟩,⟨⟨Z354,Z3737,Z354,Z354⟩,⟨Z1370,(R Z4873 u124 124),Z1370,Z1370⟩,⟨(R u109 Z2122 109),Z5775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4016,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,(R Z6831 u104 104),Z2253,Z2253⟩,⟨Z3022,(R Z7806 u104 104),Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z4302 u124 124),Z999,Z999⟩,⟨(R u103 Z1808 103),Z5299,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z266,Z3596,Z266,Z266⟩,⟨Z1192,Z4708,Z1192,Z1192⟩,⟨Z1949,(R Z5578 u124 124),Z1949,Z1949⟩,⟨(R Z2675 u124 124),Z7558,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3795,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R (R Z4925 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2165,Z5853,Z2165,Z2165⟩,⟨Z2843,(R (R Z7685 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4067 u12 12) u76 76),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6857 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4388,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1829,Z5353,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3644,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1293 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),Z5658,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2747,(R Z7589 u104 104),Z2747,Z2747⟩⟩,⟨⟨(R u78 Z491 78),Z3848,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1414,(R (R Z4943 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2209,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7716,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4086 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5023 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3260 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R (R Z4118 u12 12) u76 76),Z934,Z934⟩,⟨Z1734,Z5194,Z1734,Z1734⟩,⟨Z2440,(R Z7021 u64 64),Z2440,Z2440⟩⟩,⟨⟨Z177,Z3500,Z177,Z177⟩,⟨Z1102,(R Z4580 u124 124),Z1102,Z1102⟩,⟨Z1864,Z5430,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3713,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1348,Z4844,Z1348,Z1348⟩,⟨(R Z2053 u39 39),(R Z5735 u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2789,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2789,Z2789⟩⟩,⟨⟨Z554,(R (R Z3975 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1469 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,(R Z6817 u64 64),Z2237,Z2237⟩,⟨(R u126 Z2990 126),(R Z7758 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z4227,Z982,Z982⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4659,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1924,(R Z5529 u124 124),Z1924,Z1924⟩,⟨Z2650,Z7525,Z2650,Z2650⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3759,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1380,(R Z4886 u124 124),Z1380,Z1380⟩,⟨Z2145,(R Z5799 u124 124),Z2145,Z2145⟩,⟨Z2822,(R (R Z7669 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z745 u16 16),Z4048,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2263,Z6839,Z2263,Z2263⟩,⟨Z3038,Z7821,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3366,Z88,Z88⟩,⟨Z1009,Z4318,Z1009,Z1009⟩,⟨Z1815,(R Z5304 u124 124),Z1815,Z1815⟩,⟨Z2522,(R (R Z7227 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3616,Z276,Z276⟩,⟨(R Z1197 u88 88),(R (R Z4736 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z5592,Z1960,Z1960⟩,⟨(R Z2680 u124 124),(R (R Z7568 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3801,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R Z4930 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2177,(R Z5861 u124 124),Z2177,Z2177⟩,⟨(R (R Z2864 u24 24) u64 64),Z7690,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4071 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1590 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2300 45),(R Z6868 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3062⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3424,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),Z4475,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3651,Z300,Z300⟩,⟨Z1316,Z4783,Z1316,Z1316⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5669 u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2764,(R Z7617 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z503 78),Z3860,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (R Z4948 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2217,Z6543,Z2217,Z2217⟩,⟨(R u113 Z2927 113),(R Z7729 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z900,(R (R Z4095 u12 12) u76 76),Z900,Z900⟩,⟨(R u80 Z1642 80),(R (R Z5028 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u45 Z2383 45),Z6957,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3232 u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R (R Z4101 u12 12) u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5041 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z139,Z3462,Z139,Z139⟩,⟨(R u29 Z1051 29),Z4534,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,Z5381,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R Z7352 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3672,Z308,Z308⟩,⟨Z1328,Z4798,Z1328,Z1328⟩,⟨Z2042,Z5698,Z2042,Z2042⟩,⟨Z2772,(R (R Z7636 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,⟨Z1431,(R (R Z4954 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2222,(R (R Z6767 u24 24) u88 88),Z2222,Z2222⟩,⟨(R Z2942 u125 125),Z7735,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3294 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z4196,Z960,Z960⟩,⟨Z1751,Z5208,Z1751,Z1751⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7056 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3510,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1119 u24 24),Z4596,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u104 104),Z5474,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2615 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3725,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1356 u94 94),Z4861,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2084 45),Z5746,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,(R (R Z7658 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R Z559 u76 76),Z3992,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,(R (R Z6822 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3000,(R Z7781 u64 64),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R Z4242 u124 124),Z988,Z988⟩,⟨(R Z1791 u39 39),Z5273,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3574,Z247,Z247⟩,⟨(R Z1170 u24 24),Z4676,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨Z2660,Z7533,Z2660,Z2660⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨Z1386,(R Z4898 u124 124),Z1386,Z1386⟩,⟨Z2157,Z5806,Z2157,Z2157⟩,⟨(R u103 Z2830 103),(R (R Z7674 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4059 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2269,Z6846,Z2269,Z2269⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,Z4356,Z1019,Z1019⟩,⟨Z1822,Z5322,Z1822,Z1822⟩,⟨(R u49 Z2528 49),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3632,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u29 Z1255 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1975 u110 110),Z5619,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2719 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨Z1407,(R (R Z4936 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2185 u110 110),Z6045,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2871,(R Z7704 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2305 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3237,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,(R (R Z4106 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5046 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3467,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1076 93),Z4562,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5386,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z7490,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3690,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,Z4816,Z1335,Z1335⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,⟨Z2776,(R (R Z7640 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z534 u12 12),Z3882,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1450,(R (R Z4959 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2229,Z6799,Z2229,Z2229⟩,⟨Z2962,(R Z7746 u104 104),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3305 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4206,Z969,Z969⟩,⟨Z1755,Z5221,Z1755,Z1755⟩,⟨(R u80 Z2471 80),Z7085,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨(R Z192 u76 76),Z3527,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1128,Z4608,Z1128,Z1128⟩,⟨(R Z1894 u39 39),Z5499,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,(R (R Z7510 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z346 103),Z3732,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1362,Z4867,Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z5760,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z563 u76 76),Z4011,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R (R Z6826 u24 24) u88 88),Z2247,Z2247⟩,⟨Z3006,(R Z7798 u104 104),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z4270,Z993,Z993⟩,⟨Z1799,(R Z5282 u124 124),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z7127 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z259,Z3589,Z259,Z259⟩,⟨Z1187,Z4696,Z1187,Z1187⟩,⟨Z1945,(R Z5574 u124 124),Z1945,Z1945⟩,⟨Z2667,(R Z7551 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3774,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1391,(R (R Z4922 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2161,(R Z5811 u124 124),Z2161,Z2161⟩,⟨Z2835,(R (R Z7680 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4063 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6850,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1030,Z4368,Z1030,Z1030⟩,⟨Z1826,Z5339,Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z7310,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3639,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1286 93),(R (R Z4746 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5643,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,Z7581,Z2734,Z2734⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3829,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1411,(R (R Z4940 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2197,(R (R Z6451 u24 24) u88 88),Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7711 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4082 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5018 u12 12) u76 76) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,(R (R (R Z4111 u12 12) u76 76) u124 124),Z931,Z931⟩,⟨Z1729,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1729,Z1729⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7009 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3495,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1088 93),Z4576,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,Z5408,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z7498,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,Z3706,Z329,Z329⟩,⟨Z1342,(R Z4835 u124 124),Z1342,Z1342⟩,⟨Z2050,(R Z5722 u124 124),Z2050,Z2050⟩,⟨(R u126 Z2780 126),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z538,Z3886,Z538,Z538⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z4963 u12 12) u76 76) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2233,Z6807,Z2233,Z2233⟩,⟨(R u126 Z2979 126),Z7752,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z4216,Z979,Z979⟩,⟨Z1761,Z5231,Z1761,Z1761⟩,⟨(R u49 Z2492 49),Z7091,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z218,Z3533,Z218,Z218⟩,⟨(R (R Z1143 u88 88) u94 94),Z4650,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5516,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2646,(R Z7521 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z357,Z3741,Z357,Z357⟩,⟨Z1374,Z4875,Z1374,Z1374⟩,⟨(R u109 Z2128 109),(R Z5780 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2819 103),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4023,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z4984 u12 12) u76 76),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨Z2254,Z6832,Z2254,Z2254⟩,⟨Z3023,(R (R Z7807 u64 64) u104 104),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,Z4310,Z1003,Z1003⟩,⟨(R u103 Z1809 103),(R Z5300 u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z7210,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3613,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,Z4720,Z1193,Z1193⟩,⟨Z1950,Z5580,Z1950,Z1950⟩,⟨(R Z2676 u124 124),Z7564,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3797,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,(R (R Z4926 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2170,Z5856,Z2170,Z2170⟩,⟨Z2846,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4068 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),(R Z6861 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z4418,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,Z5357,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3645,Z292,Z292⟩,⟨(R u93 Z1299 93),Z4770,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2023 103),Z5663,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2750,(R Z7606 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1415,(R (R Z4945 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2210,Z6533,Z2210,Z2210⟩,⟨(R u49 Z2907 49),Z7720,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4087 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5024 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z6952,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z4119 u12 12) u76 76),Z936,Z936⟩,⟨Z1735,Z5198,Z1735,Z1735⟩,⟨Z2446,(R Z7036 u64 64),Z2446,Z2446⟩⟩,⟨⟨Z179,Z3501,Z179,Z179⟩,⟨Z1114,Z4587,Z1114,Z1114⟩,⟨(R Z1865 u104 104),Z5438,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2605 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3716,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,Z4845,Z1349,Z1349⟩,⟨(R Z2054 u39 39),Z5738,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2791,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z555,(R (R Z3976 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1470 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,(R (R Z6818 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u126 Z2991 126),(R Z7769 u104 104),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z4232,Z983,Z983⟩,⟨(R Z1786 u39 39),Z5254,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R Z4662 u124 124),Z1148,Z1148⟩,⟨Z1927,Z5531,Z1927,Z1927⟩,⟨Z2651,Z7528,Z2651,Z2651⟩⟩,⟨⟨(R Z375 u16 16),Z3760,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1382,Z4888,Z1382,Z1382⟩,⟨Z2150,Z5801,Z2150,Z2150⟩,⟨(R u103 Z2823 103),(R (R Z7670 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4054 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1553,Z1553⟩,⟨(R Z2264 u12 12),(R Z6840 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3041,(R Z7822 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1010 u24 24),Z4324,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3617,Z277,Z277⟩,⟨(R Z1198 u88 88),(R (R Z4737 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2705,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z4931 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2178,(R Z5863 u124 124),Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u64 64),Z7691,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4074 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2301 45),Z6872,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),Z4480,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,Z5373,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3654,Z302,Z302⟩,⟨Z1321,Z4785,Z1321,Z1321⟩,⟨(R (R u103 Z2027 103) u104 104),Z5675,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u126 Z2768 126),(R Z7622 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 Z504 78),Z3861,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1422,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1422,Z1422⟩,⟨Z2218,(R Z6601 u104 104),Z2218,Z2218⟩,⟨(R u113 Z2928 113),Z7730,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z901,(R (R Z4097 u12 12) u76 76),Z901,Z901⟩,⟨(R u80 Z1651 80),(R (R Z5036 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u45 Z2385 45),(R (R Z6959 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3233 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R (R Z4102 u12 12) u76 76),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5042 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z6978 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,Z3463,Z141,Z141⟩,⟨(R u29 Z1057 29),Z4536,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1839,Z5383,Z1839,Z1839⟩,⟨(R u49 Z2578 49),(R Z7382 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3677,Z314,Z314⟩,⟨Z1329,(R Z4810 u124 124),Z1329,Z1329⟩,⟨Z2043,(R Z5699 u124 124),Z2043,Z2043⟩,⟨Z2773,(R (R Z7637 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,⟨Z1440,(R (R Z4955 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2223,Z6793,Z2223,Z2223⟩,⟨Z2946,(R Z7740 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3298,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,Z4199,Z962,Z962⟩,⟨Z1752,Z5212,Z1752,Z1752⟩,⟨(R (R Z2460 u16 16) u64 64),Z7082,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z189 u76 76),Z3512,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1120,Z4603,Z1120,Z1120⟩,⟨(R Z1870 u104 104),Z5488,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3726,Z343,Z343⟩,⟨(R Z1358 u94 94),Z4863,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2090 45),Z5754,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2805,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z560 u76 76),Z3996,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R (R Z6823 u24 24) u88 88),Z2243,Z2243⟩,⟨Z3003,(R Z7786 u64 64),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z4244 u124 124),Z989,Z989⟩,⟨(R u103 Z1796 103),Z5278,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z250,Z3575,Z250,Z250⟩,⟨(R Z1172 u24 24),(R Z4682 u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1939,Z5553,Z1939,Z1939⟩,⟨Z2661,(R Z7538 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u80 Z381 80),Z3767,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1388,Z4900,Z1388,Z1388⟩,⟨Z2158,Z5807,Z2158,Z2158⟩,⟨Z2831,(R (R Z7676 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4060 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2270,(R Z6847 u64 64),Z2270,Z2270⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R Z4359 u124 124),Z1023,Z1023⟩,⟨Z1823,(R Z5324 u124 124),Z1823,Z1823⟩,⟨(R u49 Z2530 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,Z3633,Z285,Z285⟩,⟨(R u29 Z1260 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5620,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2720 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,⟨Z1408,(R (R Z4937 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2187 u110 110),Z6047,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2877,(R Z7705 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z830,(R (R Z4079 u12 12) u76 76),Z830,Z830⟩,⟨Z1604,(R (R Z5015 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u45 Z2309 45),Z6903,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3242,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z927,(R (R Z4107 u12 12) u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5047 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R Z6984 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z164,Z3488,Z164,Z164⟩,⟨(R u93 Z1077 93),Z4563,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5398,Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z7491,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3691,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1336,(R Z4823 u124 124),Z1336,Z1336⟩,⟨Z2047,Z5718,Z2047,Z2047⟩,⟨(R u126 Z2777 126),(R (R Z7641 u24 24) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z535 u12 12),Z3883,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1460 u76 76),(R (R Z4960 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2230,Z6800,Z2230,Z2230⟩,⟨(R Z2969 u62 62),(R (R Z7747 u64 64) u104 104),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3306 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4207,Z970,Z970⟩,⟨Z1756,Z5225,Z1756,Z1756⟩,⟨(R u80 Z2480 80),Z7086,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R Z193 u76 76),Z3528,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1131,(R Z4611 u124 124),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5500 u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2633,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1368,Z4869,Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z5770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4012,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2248,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2248,Z2248⟩,⟨Z3009,(R Z7801 u104 104),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,Z4276,Z997,Z997⟩,⟨Z1800,Z5284,Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z7157 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z260,Z3591,Z260,Z260⟩,⟨Z1190,(R Z4698 u124 124),Z1190,Z1190⟩,⟨Z1947,Z5576,Z1947,Z1947⟩,⟨Z2670,Z7555,Z2670,Z2670⟩⟩,⟨⟨Z406,Z3793,Z406,Z406⟩,⟨Z1392,(R (R Z4923 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2162,Z5839,Z2162,Z2162⟩,⟨Z2840,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4064 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6855 u64 64),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z4374,Z1031,Z1031⟩,⟨Z1827,Z5346,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z7311,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨(R u93 Z1287 93),(R (R Z4747 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2020 103),(R Z5644 u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2737,Z7582,Z2737,Z2737⟩⟩,⟨⟨(R Z483 u12 12),Z3830,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,(R (R Z4941 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2198,(R (R Z6467 u24 24) u88 88),Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u104 104),Z7712,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4083 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5020 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6948,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3258 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R (R (R Z4112 u12 12) u76 76) u124 124),Z932,Z932⟩,⟨Z1730,(R (R Z5053 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u109 Z2424 109),Z7017,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z173,Z3496,Z173,Z173⟩,⟨Z1091,(R Z4578 u124 124),Z1091,Z1091⟩,⟨Z1859,(R Z5409 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z7499,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3707,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1343,Z4839,Z1343,Z1343⟩,⟨(R Z2051 u39 39),Z5732,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2783,(R (R Z7645 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z550,(R (R Z3899 u12 12) u76 76),Z550,Z550⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z4965 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨Z2982,(R Z7753 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z4219,Z980,Z980⟩,⟨Z1762,Z5241,Z1762,Z1762⟩,⟨(R u49 Z2496 49),Z7092,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4652,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5526,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2648,Z7522,Z2648,Z2648⟩⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,⟨Z1375,Z4883,Z1375,Z1375⟩,⟨Z2133,(R Z5783 u124 124),Z2133,Z2133⟩,⟨Z2820,(R (R Z7667 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4036,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u29 Z1501 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2256,Z6833,Z2256,Z2256⟩,⟨Z3024,(R (R Z7817 u64 64) u104 104),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z4314,Z1004,Z1004⟩,⟨(R u103 Z1810 103),Z5302,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2519 113),Z7213,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3614,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1195 u88 88),(R (R Z4734 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z5583,Z1956,Z1956⟩,⟨(R Z2678 u124 124),(R Z7566 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z4927 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2171,(R Z5857 u124 124),Z2171,Z2171⟩,⟨Z2852,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4069 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z4435,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,Z5358,Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3647,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1304,Z4780,Z1304,Z1304⟩,⟨(R (R u103 Z2024 103) u104 104),Z5667,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 Z2762 126),(R (R Z7611 u64 64) u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z495,Z3855,Z495,Z495⟩,⟨Z1417,(R (R Z4946 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2211,(R Z6537 u104 104),Z2211,Z2211⟩,⟨(R u49 Z2908 49),Z7721,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z883,(R (R Z4088 u12 12) u76 76),Z883,Z883⟩,⟨(R u80 Z1638 80),(R (R Z5025 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2334 45),Z6953,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3263 u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4120 u12 12) u76 76),Z941,Z941⟩,⟨Z1736,Z5203,Z1736,Z1736⟩,⟨(R Z2456 u64 64),Z7039,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,Z3503,Z180,Z180⟩,⟨(R Z1116 u24 24),Z4588,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u104 104),Z5448,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2612 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3719,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,(R Z4846 u124 124),Z1353,Z1353⟩,⟨(R Z2055 u39 39),(R Z5740 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2792,(R (R Z7653 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z556,Z3983,Z556,Z556⟩,⟨(R u29 Z1471 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,(R (R Z6819 u24 24) u88 88),Z2239,Z2239⟩,⟨Z2992,(R Z7770 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z4234,Z984,Z984⟩,⟨(R Z1787 u39 39),Z5267,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R Z4663 u124 124),Z1161,Z1161⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨Z2652,Z7529,Z2652,Z2652⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3761,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,(R Z4891 u124 124),Z1383,Z1383⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,⟨(R u103 Z2827 103),(R (R Z7671 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4055 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2266 u12 12),Z6841,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3042,Z7830,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1011 u24 24),Z4332,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1819,(R Z5307 u124 124),Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3618,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1199 u88 88),(R (R Z4738 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5608,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2708 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3820,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z4932 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2182,Z5865,Z2182,Z2182⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7696 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2302 45),(R Z6873 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3428,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z4496,Z1042,Z1042⟩,⟨Z1835,Z5375,Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z303,Z3656,Z303,Z303⟩,⟨Z1322,Z4789,Z1322,Z1322⟩,⟨(R (R u103 Z2028 103) u104 104),Z5693,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z7633 u24 24) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z505,Z3863,Z505,Z505⟩,⟨Z1424,(R (R Z4951 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2219,(R (R Z6719 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R Z7732 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,(R (R Z4098 u12 12) u76 76),Z906,Z906⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5037 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u45 Z2386 45),(R (R Z6971 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42864 ok42864)
