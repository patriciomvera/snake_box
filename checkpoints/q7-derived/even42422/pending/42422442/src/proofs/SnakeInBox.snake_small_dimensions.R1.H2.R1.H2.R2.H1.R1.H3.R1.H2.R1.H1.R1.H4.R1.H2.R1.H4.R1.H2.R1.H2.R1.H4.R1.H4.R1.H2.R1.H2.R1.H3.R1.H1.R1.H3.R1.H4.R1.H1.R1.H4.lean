import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 95662746484752) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 109959485063240) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 9076734907762302648328) (lf 7986798663) (lf 7986798663))) (node (node (lf 4899086345) (lf 5235040272) (lf 4899086345) (lf 4899086345)) (node (lf 1450033) (lf 783720901618548780) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1130504670935449612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960177) (lf 8560081961807954444302) (lf 16040960177) (lf 16040960177))) (node (node (lf 10134659219) (lf 98966986276916) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 963865983540789294) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1130531060959739942) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007225) (lf 7305703376888051138596) (lf 2007225) (lf 2007225))) (node (node (lf 1335331) (lf 112163273277516) (lf 1335331) (lf 1335331)) (node (lf 1564855) (lf 918834384642506806) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 7969885249331675054128) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 918834384642424848) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 112158642765900) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258185) (lf 6125057699778824273932) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740152582155) (lf 94562295316515) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691405331) (lf 94563235004460) (lf 3691405331) (lf 3691405331)) (node (lf 44535523123217) (lf 1130504671069667342) (lf 44535523123217) (lf 44535523123217)) (node (lf 1071986469257216176) (lf 7305649324896429572116) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14295408773) (lf 112155286831139) (lf 14295408773) (lf 14295408773)) (node (lf 3825655861) (lf 95663954706478) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1130511270958104632) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 8560172045895129923620) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565637) (lf 10939777102) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 100063880265782) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 5534689829625983565832) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 954873077803057168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769480) (lf 117656066457686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 8560081960708442816524) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 819750793317302307) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 94566322126892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 1130522263658627092) (lf 5704933395) (lf 5704933395)) (node (lf 13724904574675183108148) (lf 6789140491931134230550) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145159) (lf 13087014976) (lf 118209782145159) (lf 118209782145159)) (node (lf 516123) (lf 819754096549871668) (lf 516123) (lf 516123)) (node (lf 5973385289) (lf 1130531062973005892) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 8560262117887677497380) (lf 3326211) (lf 3326211))) (node (node (lf 819750800901554310) (lf 117660831416406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 954875276826345536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 7969732104954111623176) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 9076861048134287851600) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 112161125400643) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510351) (lf 963886874261880848) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 891787497707888648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 98966985769012) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 810743596881182766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 828752495148040219) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 7969822184643240591382) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933621256) (lf 109957605818435) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362575917) (lf 7822338320538517733428) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130533262801600592) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 8560118003799113007142) (lf 3490065) (lf 3490065))) (node (node (lf 3288637449) (lf 810742494416699408) (lf 3288637449) (lf 3288637449)) (node (lf 1035937878814244998) (lf 117656200593472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477)) (lf 3424599)))) (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 95665833492496) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 963882476215320652) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375))) (node (node (lf 109960357789828) (lf 116553870237712) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 810742496161595436) (lf 4362477615) (lf 4362477615)) (node (lf 44535523106831) (lf 1130517865075179532) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958065) (lf 8560117990604973473806) (lf 1958065) (lf 1958065))) (node (node (lf 14161207443) (lf 900819985864613942) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7527172397661583638574) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1130538757541249062) (lf 48934106488855) (lf 48934106488855)) (node (lf 1908953) (lf 9002803831672416895012) (lf 1908953) (lf 1908953))) (node (node (lf 417827) (lf 116553870327843) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 100062001102902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 8707800048277673082928) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 100063880069136) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 116556688949326) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 7305649320498383061004) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217707533) (lf 94568939372588) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 94566322012204) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1130522263255973902) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 8707601874500905631764) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175955) (lf 5235015715) (lf 3691175955) (lf 3691175955)) (node (lf 4362543157) (lf 954858786836348974) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 1130522266074546232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975227999) (lf 7674737337554715590692) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1026915284114751620) (lf 116559172075604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 963870382258569270) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 7969660047360073564168) (lf 876645) (lf 876645)) (node (lf 3473729) (lf 9076689904751377694788) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 109959619084304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 138002668584987) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8560117989505461846028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25839664226311) (lf 900815587817930787) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716973740181) (lf 954857687458938924) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1130537656821645332) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 7969732112650693017622) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877333) (lf 8456241187) (lf 5972877333) (lf 5972877333)) (node (lf 1564861) (lf 98961281515572) (lf 1564861) (lf 1564861)) (node (lf 14564384981) (lf 1130538759554515012) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 8322285603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 112158642372672) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 7674593206973476683784) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 9076870070726705397868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208302727) (lf 107214463729680) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 117654187327504) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1130522262853320712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291535) (lf 8560027918612425900046) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44533509398543) (lf 918833285130903604) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1130517866685792292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 9076861016248450646038) (lf 16577650871) (lf 16577650871))) (node (node (lf 1548437) (lf 109964250038344) (lf 1548437) (lf 1548437)) (node (lf 8389107757) (lf 954862082686828596) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 1130531064315183192) (lf 1827027) (lf 1827027)) (node (lf 3522835) (lf 9076861025044543668262) (lf 3522835) (lf 3522835))) (node (node (lf 7046733833) (lf 918828887084204048) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 918844280381472840) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 9076626821371245559816) (lf 16443547845) (lf 16443547845)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 900818886352863248) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 954875277631717452) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 6789041407241773760524) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 6442999824) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 810742499382820908) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 1130534357749841932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709681) (lf 6051207677487115059220) (lf 15906709681) (lf 15906709681))) (node (node (lf 5704425491) (lf 100066497658934) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 918829986730311726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130512369932877872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 7674674287159932289060) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1466531) (lf 117653516173379) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 900819987475267638) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 6124958618387998687240) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 8781623053369664536624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 5235015696) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 8322285646) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908937) (lf 8781388846397831544844) (lf 1908937) (lf 1908937))) (node (node (lf 9887797121270128132100) (lf 94564442988588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 900814489917128748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396576851988690042896) (lf 1130538755930636302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 7674638249566820237332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 116553870213155) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 963865986225324078) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1130537659237564472) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 8781541981979301953572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691372583) (lf 116561319788628) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 100064014860342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876611) (lf 7674521149379438624776) (lf 876611) (lf 876611)) (node (lf 3178821) (lf 8707836088069808390212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 112156629106704) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 9076861010750892507148) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961593089371192508422) (lf 95663954616366) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447573) (lf 94566322274348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1130504671606538262) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 6494001593950499291158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825377289) (lf 918844288233209928) (lf 3825377289) (lf 3825377289)) (node (lf 1564851) (lf 98964368523316) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 9076861023945032040484) (lf 3244301) (lf 3244301))) (node (node (lf 7046750245) (lf 8456503331) (lf 7046750245) (lf 7046750245)) (node (lf 98531217785703672605851654) (lf 8322138176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 7231916385199915925512) (lf 7852597349) (lf 7852597349)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 13086752784) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 8456503312) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 1130537656016338952) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584176538450182190) (lf 9076536752677232869390) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44533509398537) (lf 954862082686738484) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258023) (lf 7896026214343152943150) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 1130537657895387172) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896633) (lf 7305658340891777351716) (lf 16577896633) (lf 16577896633))) (node (node (lf 120958896734348) (lf 112163272900684) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564735) (lf 954862085371232308) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1130538760896692312) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 7969822198936891752496) (lf 3490073) (lf 3490073))) (node (node (lf 7046897673) (lf 94564442800144) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852103) (lf 963880277192065096) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 98964368424976) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 963882478765523020) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 6789068428839538032652) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 13087244304) (lf 11476787339) (lf 11476787339)) (node (lf 11879694508) (lf 819749698503360556) (lf 11879694508) (lf 11879694508)) (node (lf 1712209) (lf 1130493675953225742) (lf 1712209) (lf 1712209)) (node (lf 1908945) (lf 7969669061156398088212) (lf 1908945) (lf 1908945))) (node (node (lf 12147925139) (lf 100064014393398) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 918829989817319470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1130533260654116912) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 9076626836764408348708) (lf 2056435) (lf 2056435))) (node (node (lf 6778429477) (lf 13087014990) (lf 6778429477) (lf 6778429477)) (node (lf 680003) (lf 918834385984782390) (lf 680003) (lf 680003)) (node (lf 53332555800657) (lf 7969633025762309292040) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506487) (lf 7674728341350577111096) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 8322023440) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 963886876812034132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 6789194529629104635916) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 107213927448620) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864357) (lf 918828890305691692) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 1130504671472320532) (lf 14027423944) (lf 14027423944)) (node (lf 68727329300565) (lf 7969930269934786052116) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145171) (lf 117653516083264) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 819754092523339828) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 1130517868833275972) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 117654187327523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 109957605818432) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 6493992579054663139336) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 8560262136579375169606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 117653516173328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1130500272620437512) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 6789077437138304417806) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 95668451393582) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 810743594733699118) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130531059885998102) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 7969786155846221561878) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261038683465875464) (lf 954873085252239432) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056371) (lf 900818887963639860) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 1130538759688732742) (lf 778323) (lf 778323)) (node (lf 3375377) (lf 7674638259462424887334) (lf 3375377) (lf 3375377))) (node (node (lf 3825524745) (lf 10939777148) (lf 3825524745) (lf 3825524745)) (node (lf 127007083520135) (lf 116556554731584) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637)) (lf 3244369))) (node (node (node (lf 1122313) (lf 112155286855696) (lf 1122313) (lf 1122313)) (node (lf 8781442908838841073806) (lf 783720897457799212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 6789194530728616263694) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035389090457605750792) (lf 98962489499700) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104730989123407855654) (lf 900815587818078254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 1130511269750145062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577798329) (lf 8707610890496253411364) (lf 16577798329) (lf 16577798329))) (node (node (lf 1564815) (lf 112156629106755) (lf 1564815) (lf 1564815)) (node (lf 4228309039) (lf 963869284760207412) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1130538761970434152) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 9002839867066505691184) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 819750793317302288) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 954873078608461896) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 7969930263337716285448) (lf 7047274535) (lf 7047274535)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 954858784151683088) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 109959619280968) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631))) (node (node (lf 598025) (lf 13086867472) (lf 598025) (lf 598025)) (node (lf 3288719405) (lf 810742495222071340) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 882782497342185484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958121) (lf 9076590795872761413646) (lf 1958121) (lf 1958121))) (node (node (lf 12013707411) (lf 98964502765620) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 95663954591790) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130533259983028262) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 7674638258362913259556) (lf 16443580633) (lf 16443580633))) (node (node (lf 303139) (lf 112161125810252) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 100060793143350) (lf 1564847) (lf 1564847)) (node (lf 14832804045) (lf 1130538762373087342) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 9076689893756261417008) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 100060793061392) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 963886874261880910) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760200) (lf 6493992581253686394892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42332338626571) (lf 94568939257900) (lf 42332338626571) (lf 42332338626571)) (node (lf 7717969971) (lf 954857684640202796) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412305) (lf 1130511268139532302) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 7674584206371291693076) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295670933) (lf 112161125400640) (lf 14295670933) (lf 14295670933)) (node (lf 4362543159) (lf 95665833754670) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 1130512370469748792) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 8707745998485074772004) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436549) (lf 8456355907) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 100064014483510) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 6493920521460625080328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 7674737355146901635140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 963880277192015888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443753096) (lf 117656200675414) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478765) (lf 9076590794773249785868) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 95661806960675) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 94566456344620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 1130531059751780372) (lf 7718232147) (lf 7718232147)) (node (lf 16443662549) (lf 7231862349700968775702) (lf 16443662549) (lf 16443662549))) (node (node (lf 963870385950048390) (lf 10939760704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 819754096684089396) (lf 1007679) (lf 1007679)) (node (lf 6510288969) (lf 1130533261996294212) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652258) (lf 117658683949142) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 963882476215304256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 9076843038133824847960) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 94568939094032) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221931) (lf 116554675683344) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827885064449117683724) (lf 1130512367248523272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324303) (lf 7305649321597894688782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898509) (lf 98960543318068) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 810743598760230958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1130504672546062372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 7305793441184017317910) (lf 16577880247) (lf 16577880247))) (node (node (lf 221203) (lf 109964249792584) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 918833286473154612) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 1130534362313244752) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 8560226090190170095654) (lf 3522833) (lf 3522833))) (node (node (lf 7046832165) (lf 819749693805658128) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 8322285632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 15771984011) (lf 95665967710224) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 112156629123148) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 9076870015751124008968) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960357789828) (lf 117653515821072) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719377) (lf 7822230229749414133804) (lf 3288719377) (lf 3288719377)) (node (lf 61028331806735) (lf 972854491231772684) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040730801) (lf 7969930266636251168782) (lf 16040730801) (lf 16040730801))) (node (node (lf 945853788350218387) (lf 918834384642531382) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418967) (lf 900815588220796974) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 828759092217905179) (lf 65426915254295) (lf 65426915254295)) (node (lf 1908921) (lf 9076590807967389319204) (lf 1908921) (lf 1908921))) (node (node (lf 1351843) (lf 116559171977294) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 100063880151094) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 7674476113383164837896) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 9076734929752535203888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 100064014286864) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 117654187327566) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908965) (lf 7674584201973245181964) (lf 1908965) (lf 1908965))) (node (node (lf 9887652990688889487364) (lf 963864884029186092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 94566456229932) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1130531059349127182) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 8781388850795878055956) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 10939383872) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 954858786970566702) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 1130531062167699512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227967) (lf 7969885242734605287460) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1026919682161262724) (lf 116554675683395) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 963870384271835190) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 6051207670890045292552) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 7969930296323065118788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 112155421147152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1130480481410842632) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 7969876222341210996748) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 43431850270727) (lf 918829992434565166) (lf 43431850270727) (lf 43431850270727)) (node (lf 99517816152213) (lf 963864884700430380) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130493676490096662) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8560027923010472411158) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825393673) (lf 10939777088) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 954862082686713908) (lf 1548467) (lf 1548467)) (node (lf 14564384969) (lf 1130517868967493702) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 8781695104366632828964) (lf 3547567) (lf 3547567))) (node (node (lf 3288653861) (lf 10939760736) (lf 3288653861) (lf 3288653861)) (node (lf 47834058006599) (lf 116553870327872) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 7969741112153366380552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490125) (lf 9076897092324469669996) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355786375) (lf 100060054863888) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 117656066375696) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1130531058946473992) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291503) (lf 8707601871202370748430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 26939175837705) (lf 98961281417251) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 7527091332868290822190) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1130522264732368932) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 6494001601647080685604) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1810581) (lf 112155421147171) (lf 1810581) (lf 1810581)) (node (lf 12685058221) (lf 98962489589812) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 1130533263338471512) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 7231952435987167510576) (lf 3277079) (lf 3277079))) (node (node (lf 3825606665) (lf 94563234840592) (lf 3825606665) (lf 3825606665)) (node (lf 48933166964805) (lf 7822338331533634011208) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 98961281417232) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 954875279510765644) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 7674485122781442850828) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 13087014928) (lf 5033287691) (lf 5033287691)) (node (lf 35737416605713) (lf 819749694476828716) (lf 35737416605713) (lf 35737416605713)) (node (lf 100948774286038799349235726) (lf 1130537656284774412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941713) (lf 6493929535256949604372) (lf 1941713) (lf 1941713))) (node (node (lf 3556941829) (lf 100062001127478) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1130517867491098672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 7969822192339821985828) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 6443089955) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 900819989354315830) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 6493893499862860808200) (lf 8523604055) (lf 8523604055)) (node (lf 3506485) (lf 9076770958549554233392) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 116553870213136) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 8456503374) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 9002749775282748817420) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 107213927219244) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 900814491796176940) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502259728) (lf 1130493676355878932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 7969786154746709934100) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 116553870237760) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416630964) (lf 95665833902126) (lf 12416630964) (lf 12416630964)) (node (lf 53332287348821) (lf 1130538758749208632) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544365527102) (lf 9002902910864219226148) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6912663591) (lf 116559172321364) (lf 6912663591) (lf 6912663591)) (node (lf 117111747322053) (lf 109956397858880) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 7969669054559328321544) (lf 942147) (lf 942147)) (node (lf 3195205) (lf 9076861041537218084932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 112158508154896) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 1130493675550572552) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 6051198666989325418510) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723237347941498886) (lf 107214061436974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 94566456492076) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 1130511268676403222) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975260727) (lf 6789194535126662774806) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972860937) (lf 109962102161480) (lf 5972860937) (lf 5972860937)) (node (lf 1564843) (lf 98964502741044) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130533262130511942) (lf 761939) (lf 761939)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))) (node (node (lf 3825606695) (lf 10939777120) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 8456355904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 7305703361494888349704) (lf 7047258181) (lf 7047258181)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 109962102112272) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 8456732688) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1130538755527983112) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 6494001589552452780046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10035244958226898321416) (lf 963869282075697204) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424633258007) (lf 819750796135940142) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 1130538757407031332) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023657) (lf 7674593222366639472676) (lf 2023657) (lf 2023657))) (node (node (lf 1237135) (lf 954875276826345507) (lf 1237135) (lf 1237135)) (node (lf 4362592311) (lf 954862085505450036) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 8560118009296671146032) (lf 3309861) (lf 3309861))) (node (node (lf 10920724719606016802824) (lf 94566321848336) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729796874311) (lf 109957605867592) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 98964502642704) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013063) (lf 963882478899740748) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 10939777040) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 819749698637578284) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1130494775464869902) (lf 53331750412365) (lf 53331750412365)) (node (lf 1908913) (lf 6493992585651732906004) (lf 1908913) (lf 1908913))) (node (node (lf 14295408787) (lf 107214598553654) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 918829989951537198) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1130534360165761072) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 7305793448880598712356) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 10939760718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 918834387863830582) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 8559928836122088685576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 7969930289725995352120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 8456241168) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 116556554829908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 7305703363693911605260) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 94566456066083) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864341) (lf 918828890439909420) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1130512368053829652) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 9076861015148939018260) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 117660831105088) (lf 12282159239) (lf 12282159239)) (node (lf 1007677) (lf 7527091336166825705524) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 972885277557686299) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 8781587017975575740452) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 117654187327555) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 109959484866624) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 6789140484234552836104) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 9076861042636729712710) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 6443089936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 1130504670667014152) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906480301) (lf 6125057700878335901710) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222791) (lf 95665967882286) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 1130534358420930582) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390102) (lf 9076590800270807924758) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1261056275651919880) (lf 963880277192015939) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056363) (lf 900818889842688052) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 972891874627551259) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 7969786164642314584102) (lf 3408145) (lf 3408145))) (node (node (lf 7046897703) (lf 8456732739) (lf 7046897703) (lf 7046897703)) (node (lf 127008023044231) (lf 116556688949312) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 9076590792574226530312) (lf 7852564549) (lf 7852564549)) (lf 3391829))) (node (node (node (lf 1140924423) (lf 112163272884240) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959783715651726) (lf 783720898397323308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 1130494775330652172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960233) (lf 7231916388498450808846) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389090457605734408) (lf 107214464090164) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407855638) (lf 918829986595995694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1130512369261789222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577667257) (lf 8781397866791225835556) (lf 16577667257) (lf 16577667257))) (node (node (lf 1826959) (lf 112163273048140) (lf 1826959) (lf 1826959)) (node (lf 8523341879) (lf 98964368785460) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1130534364192292972) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 9076626843361478115376) (lf 3227943) (lf 3227943))) (node (node (lf 3154485291) (lf 95661806960656) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 954873080487510088) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 8560226073697495678984) (lf 7986864231) (lf 7986864231)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 963865983540641808) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 109959619510344) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 9002983960264349253640) (lf 6912794663) (lf 6912794663))) (node (node (lf 9195012228) (lf 116553869975568) (lf 9195012228) (lf 9195012228)) (node (lf 35737416622125) (lf 7379508371979579588652) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 1130511268005314572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040927409) (lf 7674674275065304383502) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 100066497396790) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 95665833639982) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254355) (lf 1130534359494672422) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443580601) (lf 7969786163542802956324) (lf 16443580601) (lf 16443580601))) (node (node (lf 319523) (lf 112158642372675) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 954863182198341686) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810645) (lf 5239505895649074839560) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 7969930285327948841008) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 954863182198259728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 116554675683406) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 6789140486433576091660) (lf 1908967) (lf 1908967))) (node (node (lf 24740152582149) (lf 94562496806956) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 963864884029161516) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1130512367651176462) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 7969732111551181389844) (lf 7986896947) (lf 7986896947))) (node (node (lf 954862087049461892) (lf 112155286855744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543159) (lf 95665967972398) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 936849882931986459) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 8781532974780047196196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502000967812) (lf 13087260750) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 954863184882860086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401323098192) (lf 6789068426640514777096) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 7969885260326791331908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 109957605818384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 117656200904790) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 7674674273965792755724) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25839664226315) (lf 95668450885678) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 954857685445673004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839151123) (lf 1130533258775068692) (lf 5839151123) (lf 5839151123)) (node (lf 16443662517) (lf 7305649325995941199894) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 8322048064) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 900818886352961588) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 1130534361507938372) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3416479) (lf 8781623046772594769956) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 117656200593475) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 112156629106752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 6494001586253917896712) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 9076861052532334362712) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 95668450738192) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 116556554731536) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 1130517864806744072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 7674584203072756809742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 26939175854089) (lf 107214463828020) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 810743598894448686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 1130511269615927332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 7969930271034297679894) (lf 16577781975) (lf 16577781975))) (node (node (lf 221195) (lf 109959484866627) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 918833288352202804) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130537660848177232) (lf 1810635) (lf 1810635)) (node (lf 3358995) (lf 8560262118987189125158) (lf 3358995) (lf 3358995))) (node (node (lf 3825508361) (lf 94562295316496) (lf 3825508361) (lf 3825508361)) (node (lf 1035945575395639430) (lf 8456503360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 8560117987306438590472) (lf 15906676933) (lf 15906676933)) (lf 3539287)))) (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 819754091852234768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 112158508171340) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 6051171644292049518604) (lf 15638257831) (lf 15638257831))) (node (node (lf 13422895238) (lf 117653516083216) (lf 13422895238) (lf 13422895238)) (node (lf 35737416622097) (lf 810742497369554988) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197556295) (lf 1130531059214909452) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941737) (lf 8781623034677966864398) (lf 1941737) (lf 1941737))) (node (node (lf 1220629) (lf 954863182198366262) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 900815589428756526) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 1130504673351368752) (lf 65426781003847) (lf 65426781003847)) (node (lf 1777849) (lf 7231952429390097743908) (lf 1777849) (lf 1777849))) (node (node (lf 1368227) (lf 116553870327875) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 100064014368822) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510338127) (lf 7969624018563054534664) (lf 6510338127) (lf 6510338127)) (node (lf 3457327) (lf 8560262124484747264048) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 109955995140112) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 117656066375758) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 7969732107153134878732) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797105876965343236) (lf 94564442800163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 900814488709169196) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292552) (lf 1130533258372415502) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 6494001592850987663380) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 5235040320) (lf 3691175943) (lf 3691175943)) (node (lf 466997) (lf 963865984212058158) (lf 466997) (lf 466997)) (node (lf 9076798002144061472918) (lf 1130533261190987832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 8560181053094384680996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 116561319559252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 100063880413238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 6493929528659879837704) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 8560226106682844512324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 954875276826345488) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 1130481580922486792) (lf 15772246155) (lf 15772246155)) (node (lf 13429788191944845590572) (lf 7969930265536739541004) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43433863553039) (lf 95663954444323) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573461) (lf 963864886579478572) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1130494776001740822) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 8707601875600417259542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972877321) (lf 8456265792) (lf 5972877321) (lf 5972877321)) (node (lf 1548459) (lf 963869282075672628) (lf 1548459) (lf 1548459)) (node (lf 14564368585) (lf 972886377069330459) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 9003056033251550101540) (lf 3178765) (lf 3178765))) (node (node (lf 3825524773) (lf 8322285635) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821735768226848834) (lf 117653516173376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 10939269136) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 117656200593424) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 1130533257969762312) (lf 130305886871749) (lf 130305886871749)) (node (lf 61029808201775) (lf 8781388847497343172622) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 44531361882121) (lf 98961281540148) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 819750794927980590) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 1130531060825522212) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023669) (lf 6789149506826970382372) (lf 2023669) (lf 2023669))) (node (node (lf 1548429) (lf 112161125417036) (lf 1548429) (lf 1548429)) (node (lf 1548469) (lf 98964368638004) (lf 1548469) (lf 1548469)) (node (lf 2056415) (lf 1130534362850115672) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 7305739412282139934768) (lf 3408153) (lf 3408153))) (node (node (lf 7046897713) (lf 954857684640038928) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 918844281589432392) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 954862082686615568) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502125765) (lf 954875279644983372) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 7969633027961332547596) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 10939760656) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 7527091331768779194412) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465358) (lf 1130538755796418572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941681) (lf 6789077440436839301140) (lf 1941681) (lf 1941681))) (node (node (lf 5704425477) (lf 107214598307894) (lf 5704425477) (lf 5704425477)) (node (lf 9076626847213796245654) (lf 7896125293534955274286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1130522265537675312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123))) (node (node (lf 3557138469) (lf 10939531342) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 918834384776822838) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 6789041405042750504968) (lf 8523604047) (lf 8523604047)) (node (lf 3359031) (lf 9076861030542101807152) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3162487) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 117653516058640) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 8456732750) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 9076536751577721241612) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 94568939749420) (lf 13758472331) (lf 13758472331)) (node (lf 64324987412517) (lf 918828887218683948) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 1130494775867523092) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329415253) (lf 7674674278363839266836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 116561319460928) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 95665968119854) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 891820483057057819) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 9076689887159191650340) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 116556688949315) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 954873077803057216) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 9076473698983914684424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 7969930297422576746566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 112158642372624) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1130494775062216712) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 6789068429939049660430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593105863934074890) (lf 95668451377198) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 94566456721452) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1130517865746268182) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975162455) (lf 7305703369191469744150) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5973155861) (lf 109956397858883) (lf 5973155861) (lf 5973155861)) (node (lf 2056383) (lf 900818886755680308) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1130534361642156102) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 7231916401692590342182) (lf 3211535) (lf 3211535))) (node (node (lf 3288653833) (lf 8456503363) (lf 3288653833) (lf 3288653833)) (node (lf 127008023060679) (lf 963886874261880896) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 7674638242969750470664) (lf 7047258149) (lf 7047258149)) (lf 3178833))) (node (node (node (lf 13356032135) (lf 109955995164688) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 6641611587432091074604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 666609712476880908) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 6789149494732342476814) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389073414974177288) (lf 98962489376803) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 819750798014988334) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1130500274633703462) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023641) (lf 7969741127546529169444) (lf 2023641) (lf 2023641))) (node (node (lf 1564823) (lf 963882476215304259) (lf 1564823) (lf 1564823)) (node (lf 4362592303) (lf 963869282746941492) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 1130534363923857512) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3326245) (lf 8707691961886615994416) (lf 3326245) (lf 3326245))) (node (node (lf 10920940896786848202760) (lf 94566456066064) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 44535120453641) (lf 109959484915784) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7969885227341442498568) (lf 7986815079) (lf 7986815079)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 100059853537296) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 112158508318796) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 909820592747806859) (lf 8456265744) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3691421747) (lf 900814488306450476) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 1130500273023090702) (lf 44535523155985) (lf 44535523155985)) (node (lf 15638077617) (lf 6789140490831622602772) (lf 15638077617) (lf 15638077617))) (node (node (lf 117110136283283) (lf 109955995164736) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 954858784151945262) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1130537658700693552) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 7674728330355460833316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413499013) (lf 8322138179) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 918834387998048310) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8781289765007005958152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 918844280247222288) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 116556689047636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 7674638245168773726220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 94566456254508) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 963864884029276204) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130517865612050452) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 10939531328) (lf 14429642887) (lf 14429642887)) (node (lf 516147) (lf 819754093462863924) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 972885279906660420) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 9002947946860493013028) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 117660831187030) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 109959619084352) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (node (lf 3227975) (lf 8560262142076933308496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 8322138128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 882780298318929928) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 6493992582353198022670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95667109314694) (lf 819754099167117364) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 810743595673223214) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1130494776941264932) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390070) (lf 7305739397988488773654) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1261056277933637652) (lf 963880284506996808) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1126004373065187498) (lf 900818889976905780) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778267) (lf 1130522267685158992) (lf 778267) (lf 778267)) (node (lf 3440913) (lf 8560081975002093977638) (lf 3440913) (lf 3440913))) (node (node (lf 7046750217) (lf 13087260796) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575462789314) (lf 117654187327552) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (lf 3424597))) (node (node (node (lf 139273) (lf 5234778128) (lf 139273) (lf 139273)) (node (lf 8781505959783715618958) (lf 783720899605282860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 7674638246268285353998) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 98964368547892) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 95662746632238) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 1130517866820010022) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007273) (lf 6789194542823244169252) (lf 2007273) (lf 2007273))) (node (node (lf 1827007) (lf 112161125793868) (lf 1827007) (lf 1827007)) (node (lf 8523341871) (lf 98964503003188) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 1130537662727225452) (lf 8389402717) (lf 8389402717)) (node (lf 3326247) (lf 7674728336952530599984) (lf 3326247) (lf 3326247))) (node (node (lf 3020251147) (lf 900815587817930768) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852101) (lf 963880277863219272) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 8707800026287440527368) (lf 7449927751) (lf 7449927751)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 95663954444304) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 954875276826361932) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 9076770936559321677832) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 116559171977232) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189365777) (lf 7527082324569524437036) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028331806791) (lf 1130512367516958732) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958097) (lf 7969822180245194080270) (lf 1958097) (lf 1958097))) (node (node (lf 12013723795) (lf 107214598045750) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 95665967857710) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130537658029604902) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 8560081973902582349860) (lf 16443449529) (lf 16443449529))) (node (node (lf 352291) (lf 112163273293900) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 963870381587300406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810637) (lf 6493884492663606050824) (lf 1810637) (lf 1810637)) (node (lf 3506477) (lf 8560226095687728234544) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 100062001020944) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013061) (lf 116556554731598) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 7231862344203410636812) (lf 15638257865) (lf 15638257865))) (node (node (lf 42332338626565) (lf 107213926957100) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148170899) (lf 94564442964012) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 1130517865209397262) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 8560027921910960783380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 112163272884288) (lf 1237015) (lf 1237015)) (node (lf 466999) (lf 954858784957300782) (lf 466999) (lf 466999)) (node (lf 8191327264458147414166) (lf 1130517868027969592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 9076680879959936892964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 963886874261880899) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 954863185017077814) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 7674512142180183867400) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 109959484866576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 8456732768) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 7969822179145682452492) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 43431850270731) (lf 107214061174830) (lf 43431850270731) (lf 43431850270731)) (node (lf 101716973740197) (lf 954857687324721196) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 7674584207470803320854) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825393685) (lf 13087244352) (lf 3825393685) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 918833285130879028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764553) (lf 1130537660042870852) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 9076770951952484466724) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 117660831432790) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 112158508154944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 9076861061328427384936) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 98960543219728) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 116556688949264) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 972852292208517128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076637231) (lf 7969732108252646506510) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 44531361898505) (lf 900818886352986164) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 819750793988456494) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 1130512369127571492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 8560262110191096102934) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220749) (lf 109964250021960) (lf 1220749) (lf 1220749)) (node (lf 8389107765) (lf 918833288486420532) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 3391763) (lf 8781623047872106397734) (lf 3391763) (lf 3391763))) (node (node (lf 7046897701) (lf 900814488306286608) (lf 7046897701) (lf 7046897701)) (node (lf 1646665) (lf 8456732736) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 8781478916191355863048) (lf 15906676901) (lf 15906676901)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 98960341893136) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 112158642389068) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 6493893502061884063756) (lf 16577847527) (lf 16577847527))) (node (node (lf 13422895236) (lf 10939531280) (lf 13422895236) (lf 13422895236)) (node (lf 4362477613) (lf 810742499248603180) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 1130533258238197772) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906709713) (lf 9076861011850404134926) (lf 15906709713) (lf 15906709713))) (node (node (lf 3556941843) (lf 963870381587324982) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 900815591307804718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130511270421233712) (lf 65426780905495) (lf 65426780905495)) (node (lf 15638143161) (lf 7305739405685070168100) (lf 15638143161) (lf 15638143161))) (node (node (lf 1400995) (lf 116561319460942) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 7896107283534492270646) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8523620447) (lf 6051171642093026263048) (lf 8523620447) (lf 8523620447)) (node (lf 3391797) (lf 8707836077074692112432) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3228021) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 112155286831120) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 117656200593486) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 8560027917512914272268) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 94568939520044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 7822320301741961707564) (lf 16308920467) (lf 16308920467)) (node (lf 101553310987325458780586000) (lf 1130534357884059662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16309182643) (lf 6789194534027151147028) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 13086867520) (lf 5838659591) (lf 5838659591)) (node (lf 532537) (lf 963865986091106350) (lf 532537) (lf 532537)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 8707755005684329529380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 116556554731587) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 100064014630966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 6789077433839769534472) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 963882476215304208) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 1130484879457419272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 8707836057283482812428) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961448974183116652550) (lf 95668451147822) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 963864886713696300) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 5973155863) (lf 13087260736) (lf 5973155863) (lf 5973155863)) (node (lf 2056381) (lf 98962489475124) (lf 2056381) (lf 2056381)) (node (lf 119311374647496) (lf 1130522267014070342) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195149) (lf 9076843009546522525732) (lf 3195149) (lf 3195149))) (node (node (lf 2617548809) (lf 13087244384) (lf 2617548809) (lf 2617548809)) (node (lf 98530627489893313900199942) (lf 6443089984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 6789194527430081380360) (lf 7315726437) (lf 7315726437)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 4496818192) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 8322285584) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 9002749776382260445198) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398541) (lf 107214463942708) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508503) (lf 7822239238048180518958) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 1130534359360454692) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896665) (lf 7231871364596804927524) (lf 16577896665) (lf 16577896665))) (node (node (lf 1810573) (lf 112155421147203) (lf 1810573) (lf 1810573)) (node (lf 1548461) (lf 98964502855732) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1130537661385048152) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 7674674293757002055728) (lf 3424537) (lf 3424537))) (node (node (lf 7046832137) (lf 963864884028997648) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 954873077803106376) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 7969876220142187741192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 98962489376784) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 963882476886474828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 8322048016) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 819749696624312364) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 1130485979371716622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906513073) (lf 7674521155976508391444) (lf 15906513073) (lf 15906513073))) (node (node (lf 5704687637) (lf 100063880175670) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 918829987938271278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1130531061630828592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 8707691955289546227748) (lf 1040507) (lf 1040507))) (node (node (lf 3557072901) (lf 6443089987) (lf 3557072901) (lf 3557072901)) (node (lf 614467) (lf 7822338321638029361206) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 7674485120582419595272) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3211639) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 6442975248) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 963886874932985940) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 6494001588452941152268) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 94566322036780) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 918828888426643500) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 1130500273425743892) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 7969822183543728963604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642899) (lf 117653516058659) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 95665968349230) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 7969930278730879074340) (lf 3187075) (lf 3187075))) (node (node (lf 56628540203047) (lf 116561319805012) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 963880277192015936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 8560226107782356140102) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 116553870327824) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 792708304429342728) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 6051207674188580175886) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863934074886) (lf 95665833664558) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702591025301) (lf 6715425586424339398702) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1130522263792844822) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162423) (lf 7674638250666331865110) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155849) (lf 109964249645128) (lf 5973155849) (lf 5973155849)) (node (lf 1466539) (lf 7822320306140008218676) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 1130537660177088582) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 7046832167) (lf 13087260768) (lf 7046832167) (lf 7046832167)) (node (lf 118210990497927) (lf 116554675683392) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 7969786148149640167432) (lf 7852630117) (lf 7852630117)) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 112161125400592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715651750) (lf 6715398563727063498796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1130484879725854732) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 7969741115451901263886) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 98966986031156) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93694038668630720082395158) (lf 819750798149206062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 1130504672680280102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023609) (lf 8560036937906308562980) (lf 2023609) (lf 2023609))) (node (node (lf 1826967) (lf 112161125564492) (lf 1826967) (lf 1826967)) (node (lf 8523358271) (lf 963869284625989684) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8781478938181588418608) (lf 3162407) (lf 3162407))) (node (node (lf 10920940896786848186376) (lf 810743593928343568) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333745223) (lf 109959619133512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 900819985864507408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 112158642536524) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 6789077436038792790028) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 13087260688) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 918828887084367916) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 828740400520060942) (lf 53331750412361) (lf 53331750412361)) (node (lf 1712305) (lf 7231862348601457147924) (lf 1712305) (lf 1712305))) (node (node (lf 12147925125) (lf 109964249595968) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 963865983540903982) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130538758212337712) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 7969876235535350530084) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 13087244366) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 100062001217590) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 9076437670186895654920) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 8560262128882793775160) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 109956397858832) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 116556689277012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 7969786150348663422988) (lf 1941613) (lf 1941613))) (node (node (lf 13758734477) (lf 810743593928343587) (lf 13758734477) (lf 13758734477)) (node (lf 93089501971846011145191444) (lf 94564443078700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 972858889278283796) (lf 7718215763) (lf 7718215763)) (node (lf 13724936101522781798484) (lf 6493992586751244533782) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429905047) (lf 6442999872) (lf 14429905047) (lf 14429905047)) (node (lf 516139) (lf 819754094670823476) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 1130522266879852612) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 9076734923155465437220) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427527) (lf 117656066375747) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 112155421147200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131)) (node (lf 3260743) (lf 8707836094666878156880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 13086752803) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510375) (lf 8456355856) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 1130511267736879112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6789140487533087719438) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 98960341893155) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 7822230230848925761582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1130500274499485732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13798700558169410289718) (lf 7674674279463350894614) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933637640) (lf 109962102308936) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362575925) (lf 918833285265195060) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130531063778312272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457297) (lf 7674674288259443916838) (lf 3457297) (lf 3457297))) (node (node (lf 3825606693) (lf 783720896249823248) (lf 3825606693) (lf 3825606693)) (node (lf 963880284776317062) (lf 117656066375744) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 7305739390291907379208) (lf 6778560549) (lf 6778560549)) (lf 3359063))) (node (node (node (lf 4899086345) (lf 10939383824) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 783720901484331052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 828739301008433164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960209) (lf 7969786151448175050766) (lf 16040960209) (lf 16040960209))) (node (node (lf 82814444134824463330082835) (lf 107214464319540) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 954858784151830574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1130522264866586662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007257) (lf 7231916400593078714404) (lf 2007257) (lf 2007257))) (node (node (lf 122058542596238) (lf 112158508154947) (lf 122058542596238) (lf 122058542596238)) (node (lf 12819292335) (lf 98964503232564) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1130538762238869612) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 7674737344151785357360) (lf 3424553) (lf 3424553))) (node (node (lf 7181033515) (lf 918829986595848208) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 963880279742267464) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p32777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244068409981320372879c18d038e0714180825ea1e305146df50a9831a42a2841c7f50fb7211c3ed44f38726174c8414055872a0152275c4f309d50ec61c983b0a1df0ba436f41c980e2063418681c8a1db099c1348e6521b63cea875cdbf03de0f82874c18d21d1015628483d280a70154029818d1de53fee0c683071ff5014e02a80531de63b1c874c3051ff5439e03783e4a153185c85450e580ea400a871c77d0b6a1e84405442180e61082401c5b51042210440150e18b0613ea81ac58f2069205e4208816a1bf176c26e86c0a1bb3ce478e4753907e1d4a411c8391045427610d85d908ba41fa3cdc5e10f353ce602080868f3713bc84e450190a61e6c1a343e19e72140438583e0a1af0dac1725095891e431486d43e19e2242540338ec707c2435a84acdbf1e22425403881d91de5436e2fe848f07a1436601e8086a19f06347fd50a58dd20c52280d0a51b7e3ce43858f11219e436227ec4fd0ac6140286ccf110e123cdc045803d02aa3a8a86bc14f1e6d4356374852aa1a7052486550d18f7a20e43ab80ce878b0e6c1e250cf886e433679b815521973a8c864c03d0109431e1e890c581a6430e84087bca18315bc2b58524a17f00ec04250bd8076021a85bc39b008a42da85dc48f0ce50b4616882c906b941fe319864e9fa318cc7e844218c160e74210907ea173099c81650b788f20f0a84ad0951e2142d602b909aa14b429479c50b39082200c2da50b1831a071a39fc73f0f6d20d641f88348db71a8c36d50a58e123cdc0ab90a4a15f1f0433987f1104d025604a80dca15b053479b50ab84a219ca854c307038d429e1c9802d076142761cd909ca14b1c2c78850a384120d72850c02d20a14276024909ca13f1834817509d885a0f1284dc3950c02141c1e9509984d240b211bc6a30dbd08ae11b822b06b9425e7fe87baa12b052c76344f180220074278909385ae0492848d08d0f81423e2b5847aa11b1fc44098622a11708e423c80c0a1131ee440650518726176c26b83b08a5b0e7420c90508a5714ac2b4852ca10f01d47ec5085898e14a2841c4d9076120061cd8800862f180428783d2862b0c541a88316a10320e43ab507f8a3e0f8a1eec39d07b91dae412876a87c310dc04642e780de0f82171c2e706960b8a7fdc0751ff51b6e2da86db1006210441b507da0f62d441b48a82a0f70d8c1af8361151d41e601d80850036030236ec5f50ba21a8c311880d107e20d436e50778316010c0d250758e2a160405490430c920894839c84b0f0b20a43c247898f5e1e220d6c5ed035913ae27585749fb70dfc18744638ec6118c3d787cc84b7096c38b8fdaa0e30404092506f82460b82836c0950181072630b81c8a0d703741018095049141a62cb8524a0cf0bec42b8797907a1e5a832c7bb105b21044165063831e080c0135061803e172a82fc60507a30e541e84831904a20c282ec2a506b9416e0c686130b95416630980690389332620683f318c50ade69882b71991415e26f905590921f7641e87dca0a70e6c217905180820f12355c5cb0e321aac2ba504f868e1e8c429879a908b0dd41c34745908a1d143fa859ea09b0d8c390471f8afa1c7a1d7c393075d0f361ca83cc8f7320fc3dc47218e2a1c82825c067010d1a9e38c86a6a0930e4c2e983ff075d1a9e3538574a08f111c2bd8460a07b40f42cf50458b060ecc23e502386ea408a821c3690c921c92820c3630afa162c81fc5a1207b0e2c234c7fb0ffa1eaa231c4630aaa11a281dc5790a7a166a81cc00b000a115c056408f831600fc2f582d503550236047801101191cee02483c08e73003c39d8738a06f18e422750358b421ccc819c8510fe540c63fb876f907a1dba817c18d060a071a816c18d0c1a0712815c2ad06b940a63658710a04f0a94188502580920492811c36307154086080814287bf0e741ef501f8736062c02580269067131c2ba481f907e207a39fc73f106540766578574a03717b402583c2a0331fc43db43df8a3e106c1ef47758c1640423a1c10306b909963a1877484bf099412f835c902320443f4c8250fd1405e2ba834f02e140561ce83dea0270f9421f5011873a0f82807c6110c3209da7ecc39d201d1c7e38a871e8fa73f643e9500f8c320f82806c617038d402e0c681c8a013048408d8026a00f080413d50058b0613e21f2c39d07c9400e1ce861907c940060c6861903913ffe3da875190721d423e7c8530f9d206641c88189ffb21043d94ffb8c32071a7fcc81910721ed27fbc7f30fbf214c3ef4783908e1e0a3f1cfd50fe91f863fe87e28e8f1d1c3f047998fc61ff43cc47e78f6621043f34fd18b6a3f443d84ff58f6621044074ff38b6a3f4440a47918f2220f44244ff1840209da7f7c3191fdb0d5c13f4feb831e06441ae4fe98402091a7eec3731fb93f9e7ef83888ec33f7c1c347498e921d82559c36306c22aca3c7c8470f1d3f961cf83a10ae93f8e1528fe184020dac1ae4fdf9faa1e927eec29d05f520062f483c48eef20fc3bb47ad90ba0e1c3a5c74b0f591cde39b88010b693f6e3c687329fb320a442c478d90b220a43c6478b90a61e2a7ebc4c709f53f56423884490a3214c4284fd38b6a20347e8c83f10013f3e1c5838f90a2214c3d1438d8b1a168219ac38f066a0e322d2c44908f5168e2d285510b453f3619283730719) (ReplayFast.packedGroup 6 0x44364068622a217122c2448f3089eb13d4400510990fe127c4475107889602727f7cce70ae91d561bf8fee8b4f122402e90cb22061d5c30681c5049a035c3aa90811ffa1ef41e885a70c023c9c71a910588ae0eba881c05d0912388477790b501220344880c75521023ff43de90ff875e169c1e850b99e02398c714809105d23bc487f805b049e0c240678f352102180c85c50ff9de23c3c0e98f00a1fb1c0c27f50db81d2038c71150398f621ed40078751207121064208f0ea19b434c06850cb80ba40dc3de908101a2035c048824f1c4542ee7968ef103ae3c0285cc77b037142d671084571ddd427e78684571c49424e2fb83d0a0eb18441f1505f88ae4122823c1551ca5410e79581551d413f7601784d908ae0eb2429c37f0621211e3ab8e7090833c040f68f2c907f12242438e6c907b20f478381d31ded20f60ed81ed1dd520ee13488398c260712414c61907c520962fe90ba90170da483a48098e3615d204cc39b0131201e0368088900b01940424317872a0c5a3fec71520851fee24d90468e4f1c54393419b8306066a1d5c39307550eb61c983ac8fe30c747ee41b9830a06e21e9c39507a51cbe38b872e8e631c5c398472d8e2e1cb2391c7150e450f3e1ca83ce8e4b1c5439247338e2e1cca3d7c40321251d9e3d787668ec71ebc3b147cb8ffa1fea3d0c7fd0f951dc63fe87708e831e843a0473d8fe21cf23e0c7f10f811f2641487c88f8b20a43e2478190521e023afc8290ebd1dfe41e877e8ecb211c3b24347908e0d1a39ac8470e691f1e42387c68abf214c2af40ff90a603fa3cac8530f291fb6412883a8fb320e43ec474f90821d3a007c83f001d16d640585b48fd720242da479d900e16d23b4c8050b69157e3f5855e8ecb1fb42af43478f3a0d1a07fc76501fd1d9e3b480fe8e6b1d9c07f400f8e6a003a39ec73d001d1d063a0800ea06f1814031848907a140be30883dca037017486d500180ce42fa79bc3f921690b9e1ce82e6835b062c0d64f2980c6417a78ec39f206d1cee1cd873a87bf01cc1ef4f1180e240ba358c7190d6108360c7820c838b06340e241c3831a070a227c39f089d06ae0c581aa834f062c0d341a9831606a20e0c18d03810f061cd83c0878f0e6c1e3463d8e3618f21f1c39d07c50ac60c882b0834b062c0d243c387360f0a1dfc39b077d1d5e03887569de701c484f4ea380da42e2732c07520010f861cd901a84e301740318e5a813311d41e1405380a63ca404c8ea300ba05cc732405380a63a8c033827121d23c4487e8423219909c67518ef300a609c420c8f1d08463cdc1f3806707c2432a869c7530f610f861f085d30bf2423684987b7a11a1eda2d4c5a90ce5092e034818d04ce0712122c245069a092a763c6e90e213a8e0298ea300d2434c79b8ec721fe0262763c05321a63cdc75180691d8e018479490ff8c32108c80850d380a63a8c03490d31d8d416620c90109d473b1c77990591e6e0524751805f0132014c01e87ef80d60212136c55f068e09b43f744f3880613ca82cc05300be416287ec61900a643760359010a16f02440695093806e13ca82cc099084602327f1c61120213f660358fd89e7b425c1e8409980a60f8430e80991e7a3b1c033808d1e7f021402084389e7b0f8479480991e6e0fdc2fb839500a618742848149029e0f4c7518f110f8200f43f8808d010a204c21c801d0c46174479e84f52125026638680989c57179485b4dbf80ce02123cfc37f1fc509c6046805281330f8404c81db1e2102661f08f2900a63bcc034809907ce0fb486e426d8ffa1e7a04ccef3013236fa0e3c069031a4164309826d04e2071a6dfc05321f23a8a3d9c069010902660298ef300d20f8404c8dbf0f7621043d9870d1e6e42fc715802f09e63c74781c041010936fe02990fb1e7e01a41f08f290bee0e541e983170a063b1c1828dbe81333c440aa8f37028e3b1c794805321fa3c0c79d80991e3943f678881ed07c143ee03490a88efb1e843be50f980d24322878c03d209543b62258480838f071c180835ca1d7019404350ad810a403600980dc9e770104217904a9b7f014c674c143002a02123abc18d061a403204cc05300ce0f842e985f702e63994848818d21da436c0e286131e75014e1f08dbf03e23c4404c805700a63ca2278c443202102666df83e103e23c448758f0319d20774779809900ea186487990e91d8e05140b48ea281330f846df81dd1de606340f88f1121d63c0c79483950bee0fec04c850307a61ef441c8757215a3cdc0a684f0a15b36fc1f081f10e1a3c42278cec7060a01c481781c10c2609341338f3b1cca123c03e80d681330f846df8f2907f60774779818d03e23c448758f0301320c1403881c70382184c13390ed1e7639943de848f10721d5c8758f0307c236fc0ee8ef300e206340f88f11060a07041338e65049a33a40a1810701ae097c06f816d1c5502666df8ec7215a0f846df80991d8e43c47518f2907f617dc1ca81f11e2213c479e85d10df63cfc8488316a1ef063418386170385026676383e11b7e07c478881dd1de643c4751818d21d63c0c67481690132070419982c904bd02661f08dbf03ba3bcc67490eb1e0607c478890f11d463ca41ca83fb21523cfc18b807d02d243cc3098f3b0f7a20e43ab8301060606f41ae81671c560264732848f21eb)) (q (ReplayFast.packedGroup 6 0x1a1441f40ad811a024c2188425086e0f9c02980ad1de23bd411c8ebd029e1c2c7764239a00236fc710802901c6440a056c08d012610dc1f3805300b602b424490370f761ef47fe908108ce08e42578e2d007642fc00d913f02ce3a9401b8691075e17647a144af81c643d211cc053011a0f9c23390370f7a42043dd8ffd0912016c21885990bb6038c11c81671c3a053c3858e248473014c02d808d07ce40dc3dd8ffd0f7a42042338437086212242cc85db01c612bc11c870b1d39176e0298489011a10dc87a85db02ce443c52c45db811a0f9c02984af229208e6748803709b20eb4228845520f208e476644afa07212ba2ccc7bd21021eec7fe805b200236fc014803d20a216640718e171c6613641d681550e0a427a2ccd05121ea1bf471944af9c3a3f747484467811a0f9c02990370f7a420402d8431086e119c0718e2720023b0c0b3913a88cf023421884371e3e014c244846722923b0a233d00121ea389a056c08d0126109421b80ad20023b1489682eb8e163c3a056c08d012610942188f1b072610dc795805b030a0f9c0298e2901c60244019845705d602b4762805314b2451c25787d702561ce2175c03300b636fc01e8ea109b24534056c6852215024e04980ad1cb639a473381db0e1a397a056c093015a02341f380531d8210e42338395091201747988185225e40dc75487bb0f86038c7fe877d1e1a3c8471790011d9616647a4823920f211440b38ea7006e03f41d787390bb603147a681b905d61c1c78a459988aa17641d780370b313c36244805d1e6240dc3dc880d225e076c3868f0c9e633bdc7778f258bee3c8e2e9909107a13aa6233805d09120f9c81b87bd21021f647548f2101ae09547a586811e9211542584ea987ce119c81b87b9101a1ef4840912f00ba12248a580d704aa1ddc7544f0d9e1a1dde2e9862288cf0f9c7968ef11e3617e402d81db0ba63c3c23380e31c5240043118ec5101a3c943bb81b904aa1a24798446787ce3bc47968f1b08ce3c8a792c2f50df63cd2791c5d300b617e47918e290c46203c4068ffd0ea6035c068824d00060a64824823908aa3cba791c05b21993b061f38041085e3bd47a08f2b225e016c24490370f7a1ee40429081101a006c8a58f43211638b4071809101a609543408f449d533c8c3408f249cd7417c0178e9e812702b404683e70a6210e402080931cb639a4731912f04e236fc72b850907a61ee4406914b0d2a39aa049c08d015a14c421c804107ce014c0498ef71de2122402e85f707a21ee4406914b1df236fc75e8ea901c6388411c847920f13aa68a48ef081270234056853108720104029912f1d82024c7968489010a019c765850914b2038c71781490b33059c75340938082023402980850036019c04984678d12442a049c3e708ce024a259c5cf2121119e02980e3096640dc3dc880d0c4617442e78467029216640b387011c651666754908b1c2d12ce7628e2902ce450a049c31b00b60e8c1f3805322a240dc3de87b921021f6440680930965119e70e908b1d99024e140859901a2024c04886230962173c23387cd0e960cd429c8a34a2a30f9c762914702923a848a881671c514546029809100b603443a987d50965451e29c8a589e2f17443114ec1815a0234298843900823b0478a808500ce451a760c0ad00a63b0424481db1e1d3b0604680ad0a6210e4020808500ce006c89783e700a6076c7878ec1206e14243dc880d14b2038c712908b1e2e452e2e78622a293142452c474d871e1cca056c08d00a601ac20c874d1cb63bdc77790bf1c4242d4071809120be00cc3da875101591d36046841900d60f9c029874d1cd239842fc85d3217e3834869c7b720bd1dee85f8e0c8e9b023420c806b0846014c02d874d1e823c7c3bd90bf1c5a038c866477b89160f943088f448e9b02341f380530e9a1dea81cc1491c2d3aae2e987b68e9b01ac864806b217e0e4c02d81850e9a122c89883e50c223aac71880370f5e038c04890388e9b42fc02d874d0bf2174c8a480e321a545262e990bf219a434e8468e16a19b0244866905e8ef7023420c806b08460f9c0298f21229601ac869806b217e389c071806b217e389c04885f900b6021400a814305d203443a99081101a1dec0dc82551e4a1a0431185cf1e451d3671784570066024407191490e9a02b28a6c0e30122115c8a4914ca29f203c311514d8f620eb28a5d0c922763b0a8a4c75301a1451e0a78ecaa28b10bc78d514382923a828a0c48b07ca184477d513f88a2115406082391e8544c624583e50c223d2a869c48b07ca18447924f1381a6434c1d64e9da2623a740a48f12a27b3b147618e1d09120174048845722034404069513b9d3e052478f4f3d9e2a389479e8f0ca2730474085505f8066417a11bc6f91ce20bd411b51378bb60ec289acf0502923a6a899cf050a163c2a898c147029e3a92897c5f90c0a3cb2896c14f1e5544ae020806b010d3b3e2878f469d933b242838ecea2533af476581d71d7d449e153810aa24b2dac1948bcea24701a404451218556042a41ec83d1e2a3bb40eb8efca23f00cc2fb905f223b425c1e9511b89f215bc23e4f3d8066417c2fb8f3ca23301a441d51179c3a3b2c7628ec30bee122402e80331e7a417a88ac4890a122fc2889c5090a163cd2888c7d90f69443e70e85091c59) (ReplayFast.packedGroup 6 0x99c85645a780ca0f3a2ccc04108620222257c0230249121685f8e5088ff07447a883cf807e0212175c47f0aca1212138c65b0d41071e1398613201503561398838819f3b242848ece815b0e0418940938bee203c4068ffd0f72412424e83d08017002c03480ad0126400c7314093812602b40058069011a0f9c02980850052010401d803d1cc23834729845701de397441d8e6d107e17f40678e69086e399c26c83ad0f621ee41e680550a0e211c72b40cf8bfa119a02ac06100a9024e056800b05d6398c06a8e570126399c2848271019e32640e3814902d2394a138c0ad01aa395c0498e67029e397a049c053011a002c05682eb1cc6035472b806100d20f9c21b842f1cd239840498e5f21f639c4287911f0ef5024e056808d085e398421b8e6900a6002c1758e6307ce024c41f911903da397206ac0ad05d6398c0058069011a014c06a8e6704e23bcc72f90c9208d09c6056800b05d6398c029808d1082035603483e7086e10bc7348e61012620fc30991192162397418281ed1cbd034629f8a60819f014c41f8a58812701a485f80931c1902b60058069011a0f9c02980ad086e10943068431038a093485f80cf01c6436c86480851c52389c71684af1c2e00a424485fd203613643dd87bd1ffa208c2d483b0819f002c0568069217e18340e2824d011a10c4212843707ce014c067848900ba034406a82711c5a024422b8033220109c6034860d038a093485f848901aa0174138910f1c3a0f3c3dd87bd1ffa4204069800320a238cc0a787051c4909c602e8489012200cc069913d210214243de83ce81ab01741388e3121860f3a068c0cf00ba014c244800b015a01a485f860d038a09340468431086e0f9c3ab80d1213203547168f470122180486340d580ba12242cc80d50b4e420401987bd213638d22ccc05d1c4e3c9c04890c52135034600580ad00d218343ab8ef3019e01740298489217e0714126808d086e0f9c2cc8f4501a238b22ccc48914b2141c7488f1881a3406c04890c4819f002c0568069217e0234218842507ce014c78d8e2908ae034471090991e02033c33d8f2e81a310c42128f1b00d242fc714803300a61874068860d038a09341f385991d8a016475384d70dfa3cca2ccc069084a10dc7798e5b1e1d09c678f85091d8502b60058069011a0f9c02980ad0912017473590fb217e09c47a78e2f0c02038c1e887bd21021664765850f14b109c60058069217e02b402e8053091202341f385f707a21ee4406827101c6021402087771c4d09c604683e700a602b4244805d0bee0f443de800b1cd61eec84080690b323aa421783c9217e445c87d90c914b221f42878271219a38d2754c06907923cfa753c09108ae3c4a752c03308ae3a7a750c59f0eca1fd274fc4b10fae1f547fe87b921fd3a7608090249cd702b402e80530912002c034808d07ce39ac21790bf1e7a3a440718e271e4a38ba748c32f146139ae00580ad07920234420c4390d2301043d940ad801601a404683e700a61a442988423015a03442e9884121f642fc79a8e290bea434a420c08d0d22108c005806900a639ac7109119108139be0b382e29cd7023434884230a620344056800b07ce014c03490bf1c52038c0494e5ba192410a718cec31c4e016485b42098412172a06bc67d0bdd035606b800901a93886801910a8d23002c034808d05d63cfa2ccc3050382093406b44af80d220ec85f8e3085d7002c0349002846f444c76240d181a23cb421b8f2a81a3108c2128f408127417c02dc457046d002e0058e5b012639740eb8e6903a61c2c72f400b811a0f9c029805b0912017400580d11dea10dc2178f3081a3014c049800b1dd603a402d8489011a03448a48ebc81a303a41f390011c420244175843101a23bda175ce211dde00cc88140d181d2017424485f707a21ef43dc9081101a034c8a582531df219f477d400b80b601740298489011a0f9c81b87bd21020344046800b086e0f9c02d805301260bac7828ebf0b3212bc86d45db82ce3a6a2ccc05b0126014c04683e705d63afc00584371e0a14242448a58801702341f3805b00a640dc3de908100ba122400580d181d2093c06b400b811a0f9c02d805301263c1c175912903b63bf400590db01a212be29881672269002e0498f0703b63bf400580d18e1a3c12005c093011a0f9c02d805305d644a428483e7206e01743df876b0f7a420424480d701a206c4005813285d7122480090db2195016e049808d07ce014c02d8eeb1de203a4212806b0832450477b90bf1dde42d471084b12222417a067c5d9012200cc10d80af1ffe0eba02dc053011a024c25790bb086e3cac02d806705d5016e25790bb08623c6c21b8f2b1e02093c02d83e7217e033c175cec5029e0baa067ce2908ae00cc0488f0101d2166475084d9075a1ec43a980ce8b33040485c8142895f0f9c212806b083242fc86d806b095e075c127805b22623c84717809108ae034c3a987d5096112be7838eff1c4617e478384679d56417a138cffd00ba0e5474f8e2701fa02447358738847311548244237a22212c2056c0ad08464512056cf2b08323c7a049c08d07ce014c0498437084a10c40568e5b1cce398c73082710c0a08e472b850907a61efc3f6814f1cbe08dc3828e6e847340046df8e0d005200f422b8e5309b20eb43d887b91e52))) (q (q (ReplayFast.packedGroup 6 0x3ba40a5814d04763e82210c0051c123bcc2108fa102ae3f12055c011000a38240ee81f103de07a47b48fa11f2a3d44025804700863ecc75d8e51080e02ac7dd805710823ba418281c1049a099c747809101be4252420c005028a3822055c0051c1207c47d081dd1ed243a40a28ee880b73f240028e091afe016c72880ab1c663d444208fc703ba07c40f783fb1ed23e847ca8e311f7521067198f51000a38246bf85e3035606a47338fa103d607647ca8f69108201d47314e67800a38247308f9510fa07547b4860d0662070a730ce610475398e34e8fbb07ea3f02730c0051c12102c72dc69d1f8138ce0028e0907ce07a40e781e51f8e3da47d08e331f7601d43ba4e33800a38241fc823a8157001470480ab1f8e38cc72bcf51039e07947b485b99f423bcc2dc8ee89c6700147048d7f0bc606ac7198ee91cb63da40ec8e571f41396e03888409caf001470482d31ca73aec71ac153047538ce0028e09029605147d082d31d7502ae0028e0900fa00ac6bf81dd03e207bc0f48f691f423e547a88e3300ea01c40368fbb1dd23a3c0a2809120363aec3dd82d30e9e069410780aa9c6708c487985b7035606a4163822904be0d7418181c09c6301d430c90f3046308c416781a49c53105c1e148398c32071202dc0051c12016c7a881e9039e07947e38f691f423bcc77480051c1216e60a6823b8e1e3f1202dc0051c1216e47d0805b1ed207740ea823a8b73001470481eb03e208ee7ca8fc70466121202dc0051c1235fc02d823b1f29016e02d8233035241dc2db85b9058e43cc12f801b03860834181835c847707bc7e385e31de606ac77482d3038f051475d405b859e08ea002c05b011a071c0028f95086e3f1c0eb8838838f016c0e3802f1f81071e0028f9500b638a47d081c7008210bc04580691ed2075c3878fc6838f00147ca8e5101de071c7748fb30066115c046805b000a3e541f38423086e3eec7e3806103ae3a7c7188f68838f39447148fa100b600147ca80671e763ecc04683e7084610cc21b8fbb1f823f1c077845720be1ed43ec81d709623da42438489060a3f240e38e8e9c5300147ca8e2903da3f1a718c069090e12247e480d51d1d38be03490d89c5b17ac0d54e298e12016a713c069079d3886152837f062538762b085289c2f16dc8084e0d807e022a530c5b7035121f61b58fe8890b178c0d4405b890a016a423c4d9076112160028f95090a3d442ccc03f1b7d12160f181cb03be3f1c7b48ef31f4108ee11d81a480b716647dd806b00b612122ccc5991f8a0f24295808d000a3e5443e8fc7108e075c7b4484787ce3ba42848e8f00b221f47e385f707a61eec7fe8069108e3f042158fb30f5e432475d48479dd214247478005108e3e5243ecee90a123a3c0028f95086a3f04423c48901d229622ccc05b1ca213ce01d8804826714241f883d280b73ba47e2805b1d1e04cc03285988267016c7478065000a3e540998fbb084a107c7e386a103ae03547b441339f8a3ba402d8e8f00ca13cc1f383c900c2142429588471f8e17dc099908907a5211e04f8431086a3ecc7e082eb08ae293a099c0051f2a07b40f18fa11ea2023c09944f387ce00147ca80ef1f82107c423843521923eec7d98fc71d76018428480330bee4474279405b9dd23f140028f950122038404683e700b6432402c80051f2a01ac0348fbb1ed21424302824f21a20f4a02dc05b1dd1210630685e3216207140d5879f035116a62f681aa8b33021c01e805b82923aea002c47f0b323da488c8fc900d216a4747805b1f76017480d848f0f761ef47fe90811082394404880051f82038c069824d205a3f1c82f86911f6500160028fc5005f10cc04640058b323da403488471f66001475d88411ca200bc2d48e8f22323f2402d8fbb20361eec7fe84f30d3a3f1a423c04108560222420c59910733da43bdc069217d1dde2f681a880b716647b491191f9201a40028ebb00b6394401d80890832108c2128fb31f8a3f1c2f985cd8ba6423202dc05b083e023202dc5991ed244647e480051d7616a47478fc10916038c7ec8419084610947d98fc51f8e016c3d745998eee3f1423f80051d7616a4747877b1f8e20e403385991f6600dc26c808d086a10947e08fbb206e1eec7fe83b1075a17342ef84571ea2394401f883f846606a241ccee9000a3aec3bb81491f891dee3bb8fc5000a3aec0e88f51007e36fc0a48ee88eef11fc2d48e8f000a3aec046842f084610cc21b8fb31f763f047e38037206e1eec7fe904920be11447289079046607447a8476b807e069223fc3e70119001623f8fbb00d600147e2842321b111fe01e87b31ed202340028fc5085e3ecc21b8fc708663f042d48e8f00ba17dc1f3848907a21eec7fe905f1ca200f40ed8fa103a23d4411982d30349001601e80051b7e3ba2002c03d0f663da40028fbb00d6021c212847f1f8d001601e87b31ed218143bb808d07ce01543e088130f861df43df876b0f761d3c28485a91d1e059c728800505d20ccc31882d71f8e04ce78b8fca800b024402c813303720014126825505323f24107868b0156038c7e04777829e3e822d4c0650b523c0c7d945a980ca02142d48f69011a0f9c0328013005200fc01e8f511d76177c0e88fc7086e109421a8fc51f763f0426c83b10f621ee4794848701ba09ac7e445a980ca) (ReplayFast.packedGroup 6 0xa9c16485ef02e2027c05a80bb01e6009c06190c6a20b2b4c5f28373166a0a640fd81b10d42198412c50c7a18609fc05581bf0b9517be1da85ee9b2301f418d90c71b21440e1d984fc9b230dac03e8baf21a62cd40d881f303260b94086811f02b2049c0988c430a56433c1eb8c3320d602140668d90a1a70a5c43e809f017e03ec8698c1ea18f0dac1ab82c70492090c04f8297218e03ca880c32f066918de1b189d713a61b2436290df109e1d2c811838b166a0dc41b98baf054a43fc38d863706da0d7287fc5cb0dce06f418850f586ae0922879c6b52165437e35986cb21be1c8a373c6e30dce172a3d0c0a904491e1e3d08786815b0a9405650df8afe30f2869c49d186543361b590cca1a3127486550cd852e067c1008242a19702a47a450c7966a43160668c32a18719d433b85ca89eb161c27a409387d2024a752c3e91d4940d638b9034a11b103c8464fb786c63eda7eec6cb1fb93aae2f48eaa8abb16142ae50bb8be6452a801c05720053d2e24d8f4a84b7165412d413380c204ca0e3c031038d211e01b88468ecf058c3b340ff82c603fa39ac1630e6939c61bd8e70812b01b404a4fc58bd63f123f0c57f0fc1428620290a081ab00dc06a472786d21c9a85cc5e303550c5e0308316a12b123c2fe82530c6619ca166c2cd21291dde0258776905301d441441ad809606b285bc12102e13f7615281231fb939c62c98e70a16b1b8c3738fc0a13f0d8414983849d570efc2c38eaaa133163c2cf455d82461b2c27d42f190a21ccc397855d05e2140277cc5390b451d962cf850da0661cc2275c5150e6111de02484eb1df111b6286876485ff11b423b857485fb0bfc19e82fc8ce318cc338509582061aa2846c5d30f6e428201cc0390bbe0ec2845c067204142061d98442a0c300848305051882611ca823c7e30e4911ce23983e0847f010c11f5043808e3c9a81cc04b1e4d40de41886c08e7f1cfc86f423f8bce08fc0d4501f89ba2c72793c2351e4d39462f58e508e1f1c3c170500387de0f42800c071060a07027ffce5103560b4c27d483980ea20e23a7d0a90a51002622b83e9006612c475287d700121d3c0574ff58e1210ea7f1c48709613f7619882e08c6b18d482d4fdb87360e7421f4fd9833a09027e5c25516213f2604880e1015d207640e9019075d3f1e09183329f8b0b540d34fc18ca2195c2e54fbb87420e742934fb78afa3f9c3924fb38b2e1ba409f85289f431e5c3d346398e3618e42ba4f95831e063413a4f69826e04f40134f51898e151c27c4f4f840e09ea7a6c39b073e11ea7a5c57b08c93d261488f4780fa03ea12dc1fb019a096a7a2c58b0b1e2f827a1c4430876182c1f2425b850e0df4337825a9e7f168c07b87638ec61ffa040c291010203ea27ac17109ea0baa79ec62707aa10e2755c5e909ea0f1419bc0bb02e1089e2b7856b0a51088e11383370445138e7d68dfb07de3eda13ec4bd0a6a138a04bc0970ae909e613e835304f11ff62bd8eab0ff93cd61c787309e671e2c12b41c38c2e070a798c1fb050e202a797c4cf02153cb603681c09e373c6c4244f278bce06a2792c5e7034d1c9e32485810e4d3c862c087fc88cb111c2324f1f8afe1c8a78ec6610e653c6e3ee84e29e3306ec7ed4f178e7a1faa329c6590ca6172a789c3770e613c3e19488448fc30d9c35e87228a2b1f8428a4f0d854a0b82781c56b09013bee7ef87229df317941e24ef18ec21c8a777c3871dd33f7c39247998f320bea767c56f09011e461b387910e453b3630981c29d9321443994ec5839e3d72761c5e703553b0626385269d7706c417c4eab909a1f2c2cd4ea98db23b6a753c61507b93a8e2ca84471d1d3a4633787328f231e441614e8f8e661f4c24a4e718db21cc23f0c7e110b539b63d0884c9cd717ac0d3444f889e15d2733c84b0f921192731c0470349396e09386cf0625395e2f181a69c6301cc80a426d897a09b2704c103056108ee0378fe281ab137489b405180da0352002c0051c1201447b4823b039e38c40238f509c6308ec0288f69000a38240e781d903ba3d447d08e311f8d08ee0028e091d7608ec72b4e35808606a211dc23b1d7516e62f68e34847708ec7e380511ed200140ee8e0880a300147048e5b1f8e01442dc4e61808e38c2028c0051c1201440f58f948d531aa41584e5b800a382402881ef1f2935fe02385eb05b606aa31dc04507810c062f6804b078d025e04b8f1c846308341ae405180a2184c0028e091afe09a40e281c3003600443428fc703e207a47d08f5106060c04118835d045218ec1064e5782a23e82729c10105a60492728c2d5035538d602583c48a373fd41d745198a3614642ba409584ce0252719c4ef0e7513d602484f48133011404c4e298bc238a2718c5e310830b4c0d5442180e61dd20e3c5df220902ae224863c80b70a9418940519f920014704805b01563f1c0e380511ca2010c72b41c78022005400980051c12071c7ca84211f66100472d4421800a382480f8e611ea207947d041c7800a38240f581e11f423d440258fb30e1e10147e2405181563f1c0028e0900a23e540ea81eb03c23da47d08f511de6011c0e38ee880a302ac7e38011000a38240288f69039e07647a88fa1008e394a11dc0051c6a3822028c0051c123a8c8168e8f049a014404880df212a3eec0028e090842)) (q (ReplayFast.packedGroup 6 0x1e9c3c0876f065e3f54198807d21be3f1a0ffc29506c60dac8aa832f070a1e8c3d287a90f4e21443c587951faa1d7c3c087c50ede478c78f807d23de02340ff88cd11a22bcc5868e71165a0a8c0d991e102c2057c08682f522da46f43978b170afe0e9425387250e46104407c85d70c661ad44018824a3c314c42a091cd164d07fe03e8e9103fe2e7a151d1e103e907fe7488e71036207d40f981ff0306175461591e112c20a8a8f7c07d041e0acc1f391ef119a23445798e71165a152c8e68b270afe1c9439185d70d6a2c842ca87310e661b5c33185b523d6479413282f503ee066c08a8158a3df3a4475d8b9ea3db160422c8724a3d707d40f985d522193aee74883e7036207d40f981830baa07fc4cb82a3a3ca1cbc75d866b054644328f2c6d30dae443639b910c83ff07fc3328258a3c31c348f391e10d3e37128e6c4c70ab93c7e8f19155052a0d8c19783850f4e1dbc3d487810f4a3f543d1879510a20dac03e8f1f011a373c34d869f1bca37848f591cd161a1024253816123ca2c5a8f5cb910812129c0b091e5173147367488e710362442c6e386b30d961bfc39191e70afe308a78fc63123d62bcc7388b2d0a963c7c36791cc9e3f1c4481486b31e3e2c9a8f5c63100fa0dac74891e9173e442e0d8910aa3d31acc36587230afe30928f3c1c31cca0704038852aa3c70acc1649155052a0d8c19783850f521d7c03e91e2a3cb04348b651e3966a300c8efd1df186547866e484091b95477e06691dd894203e212ec0cd04b9386e15291b10f3e1c6470d51db86e60c941c442fd82621b6417e51d98362475e03e910aa3ab00f416e51bfa37e2eb28e9c2c900fe300a8e8c3630e45473e71c869f1c89473639885951641386e152879f06fe1c6c87f44d589aa386a8e5c77705c546868d0821ea393027c05481710b0e30728e3c65b048947162538080a32f02a40619196a387064c16f51c186a609228dfc1b116653a462ca8e90a37b2c5c59384a70b0a45ac07d4d919b2221728ddc5b92373158c2b78482a36f1a6c38851b5832245ca8c5c7230b02462a781c5611e0545d68ba817ea3671c6c102835ca3630dac0cf86c905bd0bc61788258a35f198435051ad8e9203e28b6c0bf22d946ae0d88e74a35303345e751a7854e3f828c0c0db230146967908e6d9cda119219bc11f066d468e0ce8084a343064c16e519f896e09c28cec3b31ea1466e351873ea333092434a8240a32f127407b519586d619640cf8248812f05bc05f80969e670dd481181fb1e661e8a8c9c4b720893fe67fc864ea323046408f8026a31f0ecc175518d8eee13f2837c36d20dd11962c0864908c9462e35986cb0e421c8c31f857f0bde30428c4c1b106463d4a8c3c3b5228546161ab834d0411460e1ab834d05bd460606c8026a2ff459c1ab834d22f545f615486b08e7f1cfc06a517b85be0b8402381a8a2f322bc45985caa2ef0c9454b5175818603e28b9c2a7004d45c61b58fe11fd60aa42e5516f8b0215fc60846378b060ecc31b84f68eb71f1c3ad516d8b0e05c28b5c09f02e145a68a1801100820f9422047498e921eaa8b3c27722ba09ea106c44908960832104cfeb04120d728b2c28d052629f28b1c0430909458603e9134a2ab0dd48aa515f80da42a28aec06d2161456e19a87a90ebe456603e80f8a2af0a4c869515586e62bca8a9c2a906b945461cd839d087143d687a82e4a29b0d747f582050b9545260208dbea28f20343dc901aa28b008c0a15143888610e403583e4a28301a40e042fb8b060bea89fc2c706b944f60918170a277059c1725137851a408a89ac0cd093a03e2232c0a9093a11923d0c6490f4144c605480f6a25f0814055511f82ce120a881c54d22053f9e1b98fe69b231d2c1c445ef86de02fc12342c996fa311c164857717ca0d8c2f7863f223d17be62382c91b222f9414a85ef15a6434c2c38c1ea1a70d8c790880b109e0cfc3a5838a8bdf2f942f7863121a536462bb8be506c644a43d287a90f4e3f543af87810ede1c94391863f0d660a542c38c1f1e422b4c198870d0dee3642896c38106b944a618d9113852a0cd241fc043107d18de2b7847a85f70dac09180bf02e10b266238be506c60b2417d863f0c6e444c88fc725109e44763a59117852a4402889c5810afe307c8828c3c8c6f0a5431b51058a9a048c88142fb97ca0b242f782950c620cbc03e83350f461e943d487a70f161e547ea875f0f021dbc8698ad31e42307c25b836d1f8e2ebc1b9910505f60b8416f8777218f059c17542fb8536444c0af90c705f5444e153835106da275c4e981270262310c2cb817f221f030c06c80db01e6009c04f811f02e1434e5f28295065e0cd43d3876f0f521e043af87a30f2a01f41b58fc7175e0dcc88581b121a62cd2885c1f303260b8c16f810d0536058417c90c78a621b3c3884fc7854a0b8416f810d0246064c0b08159187a07cc29a8127035e429462145ef852a0d8c86f884f0e964402164c63117ca0d8c1988baf052a3f343d28fd521be1c3437b82c90c7e1c942c0857f183e30f47e3910285932f9414a8baf1f9a1e941b687a70ede1ea43c0875f1faa1e8c3c5807d0636275c4e98d9115a63c8460f84b7220a0b242f782e502e21ddc02184430fde10e22f7c10d02b2049c0988c43044e059c24042c986da0d441ab82c70552) (ReplayFast.packedGroup 6 0x1fac4678c7f013e0284052821d02e204348ef8d0b05360b2c67085009a1708340b982991a164834769420d994239e41ae869f041a1202467c587005229f41b681f9042a084c4678171190246fc71248cf919e030c9024c9f966a2bcc0148b3314fa0da48b2837b16060e2c3d1885123d62c842ca87310da61ccc2fd86630f4e1dbc3d28fd5064a1c5446888cd06da0d4483782e1164e482c2bf86b90e4a1fac086816702ea05e48e780a1014a08548ef8c9f1cb248361798346a3bf032c06f873d025205628e7d1cf09163842839cf2120e6088a8e1c2dd0bd60b82231c0a90c92129c1d2846301f539be3d4875f23bd31fe3c1836d2386087c63f81931cdd46860398142a25b0db404f81672341442e811910b0f45234e152912c919f234c467836d02ce02ec05a82e106a20a945798e71165a165c7b4817ea3d700a435986cb2415470e3c191c3068d45968b291eb1605482e5818b3314fa2cd4593916506c248260db857f1df5481e054920580fa03ca901c49d2261480659391ff82463f5a8fec2df0bce45ea111c0a90c92088a8f7c20d06b947ae1468287154d0bc61be878b05e106de1bb838a836b06dc0da8f16a3870a6c8e1821e9faf15247eb51d58b2e05fa8dec327235301f40ac4fdf9fbe0e2a8d1c597027e05fa8afc25b1861442e4288e91157d40661bc837d175d3cb60f38f5c9b6f371c6db81e71b993b462b8856709f1146e22e851a9d8b03b46ca430386063c1c7628dd886070c0c0ee81e91dd53a3e2ca8e8e9d9b06fc13f4ead836247aa6cec29505162c0a181cdb903a237120ffc36b033a442a014c029070607fa12ec1eb03de07547b041ff805207fc12e8ead06063672756c25d03fe00a441c835123aa01f41c0817917123b341938de71b2a377c2478bce908f0c9c5c4425d83fe00a41c08b89108e0a045818371036209745f2484783fe00a41c0817917122c0c14581b1235239ca33ac4cd0dc21b148be40299d5a0cc40ff893d128200a433a81ff17ca07fc0148ed1040209ec796806d17123ab4867915f040209ec423807d02e636d45ee8fd98e1a14aa6dac6d9026236d2756c1ff127a25040148e1b03fe3b44796893d128200a41008b890cea459c13d81bf0c1a24f44a08201108e01f419391f71bca373c8d381e31d5a46027aac56d02fd3cb60ff8941127a00a476886751fe13b4614b80289d5b06746dd4de987da37ca423c36b1fb11dce152830e8bbf37a46d782f51b8d00a60ff802916062f9414581af1e59071e2b18170805307fc8f791bd1606083c1598331171201f40e391fb234600a20e3c07d051606c48fd806700ca3b440bf8e730262165c0668c2a80530a2c0d891fb1dd6432404690bf010a3ab41f38e37005201047aa85df03361dcc80c8847038e3d6c2198f58a3f70a2c0d88dc4a3f3364c70780ed1cf947de8fa8c5b03da31aa8facc591a1a07c468b4d879b26361c0718dd4a3e7343467a81d918b147c61ab82409e5b0df412e4d9d9e5a45047668b0300fa2f946ce8bcea3df47bc19891bca3df07fc5818b8903620a045f291eb86f209726cdcd8f1b2a079c6cd51e386ba15cc04e51bf85960d723c6c6d917b909765e7825d0f1a3a428dec1ff160624f44a0836b00fa46fc8de82a5236647548f183130c2e07140368be5179e19e46cec66f019a36728f1c2a523c547561b587b3033a47528decb0317123b348a083271bce46f45f251bf83fe24f44a091bf054a0c3c8f1c13b026a0dac8f09063004e0d74059857302e602728f0c36b033a047c16e51bf83fe2c0c03e8b89231646fc856c065215946fe5c48327036246a473a51bd8cde2f3a8c5c1b1064e371a7eccfd901091db63ed876c99d3019c6745171837a09da8b7c27b04ea184c03490b09fb342fc7ec4675858e19d433b90c30e3245c271fce3f1bae037c73f5155a39a30442bf84db0e4544f61d184e0a19b15040b04fe187063f82163c659219907fe163832f052a45541bb89cf139607fc14b8201066a1e8c3d488510ebe1e048b7913d175945be03e89cd13920e0c61885950e621ccc36986d70cc2198c13d8277018606bc07c84a123d5455662382c7852a0b1a89ec3311c350b1e19781ff06c60a5c10083350f4a1ea47ea875f0f0201f489e829704020e0c8aa8193033a0b1c0f98dcf035e021406d8274a2ab0a5c100836b0482090c8aa809f017e18fc32c812301e61c9417280c30b020aa413a827b12f618d2163c38304020dac0c982d3058e07cc7f081af0ace316413a817101b642fa8aac241048602fc31f916f0e4944f6359918aa21702e41204fc7824e05fa412c12902221cd212ec66f04b907fe0ff832f00fa2ccc1ba828d06d60cd43d187a90f4e21443c587950f021dbc623872f054a3f741c08331187620946208e5b8dd204fc18948258b2614d43988e5b02bd1cbe59991bf175a07d47388ebb0c3a3104600808d0546371c88586ff23cd07fe1b1836b052a07fc397837707161e943d487a71faa1e043b78fdd104a3c7e19882a506c62c9c03e832f0afe1c8c35982df05c2064c08681f302b205840d781270a6a4294596482586620dac1b1837707161e9c3b787a90f021e947ea87a310a20a9474891e905be0b840c9810d00fa0cbc0f98159035e049c1c0830e9007161489e472f83fe0a5459a836b06ea0d8c1c587a50f52)))) (q (q (q (ReplayFast.packedGroup 6 0x59c80c409385c617b419790b1219e3abc7b58f6d1ee63dbc7ba804f006e0fb42fb809322951dfe01481b50cc231fc1b6894117122f3c5f290c306f6165431581a3230209d40d7873310ae1dbc3bf879705220c9c8eb41a3823e068c171480b8e4e0824153835906ae06448a981b5005209ec0bd817312f606d413d802910160a4c6da918121a647626dac11f05c600fc1978dcf1da60514757497b854e06444599181023e0b8c01f8f1e901709ec5538941179e460415191a517891c9e0da82090552064401486c90e4e19848618c7f1282275c4cc836905260ddc2ca874d036d1c9e36582090d6606d41ab82a706b206448a9802904f605ec3938efb101626648d291d890170a4c1b181b504f61b2c35991810546434c60f920918211c9e1538191154e25045e7918105462f1473687268413454c1b681b5005208244e589cf15a22eb45f1837306c20a4c1928d0d213e0d743d287a703f21e0c3b7912d100638e461d91c90152043408f8119183a460473c80e301be3dbc0b084b70a823002104d15306da00a410482e102d6059c6da866118fe202c1cd839f12820a4c869897b0d0e11f2405c02922a608241b682e102d6059c6da8661036a31fc16f818b0232047c15991810cfa1a1c34191650bda0bac148913b203243246df808d03f201ac0bf82c9101610e42cb8bc51732305c37a832f0db23dea8b2c02922f531fe5538c7f152e2b4c55f837306c616547a7cd910e6536d60da80291b6a16f42e2917e9b6b0db416f818b05c2046408f81b500520acc8af918104f63d3c13c81f9004e01c4034917b23fa12143bb817f0b761a842b5859709061bac25c82c91e3e0a444058b99182e01f46da4f1f954e31fc03e82951b9d08268e781b506da454c75d80290d921b1478f867722f21bfc37e86870412250448a89ad22a20a4c19289630a823dc2104cebb0b96082449e891105260c946864f1f8d8a1b2435991cf00521bb437f86fd1df60da478f894113ae26b414992089e3f06d48a9910b06da3aec2e58f1f22bf442c08f915e9e3f0da40da836d22a63aec01482dd2146005400882a30086197c0b886a10ac615842bb87231e3e09e40bf90cf0a4a050a78fc369056605cc29484b905920a4478f4efb954e31fc54b8ac506e60d8c2bf8efb0711457e08c91811e9e09e40df8026a2a70e0c0da513b84b647d4137835ca217063c0c68276a18b0db4401812319c1428e16e91c30351406613a8b2700d2096a78ec2a50d921b1487f4ebb8e36428a756c4c70a8e160c1d984f69cdf04ec09a80269cb72c9c03882749b0f1c648a94b27964e09ea62bc2071e9e2c9e13a8a7d8c2642c2419c5831065096e6c391f901be039c71e41b5836a0cc412d472f813e200a19bd20318390a8e2c3836d066d096e014916506da06d418d8a7d20321bdc151825b188e2f8c1b0838500fa1e8c3d487a710a21e2c3ca87810ede1cba12dc029036a29f4151825b036a00a48b282a303622c9c5f290c51e652c9e0da802922ca4064151836900fa1c540fd829906363ab41c287a30f5221443c587950f023aec0468c5723f6376c28081c105e601c46d642a3a032459418d8ad115a62a9c54b8363070a01f40d887a30f5221443c587950f0239c475d8acb15620234151425b975e096c5cf4a7d805206d414c916506362ccc53e8b3516062bcc1b4837721a60cd403e8b170f461e944288fd51ce22cb4386870b239a2c9c2bf87250c7e396c25b8b210d42165478e4e5b961a02342a08dd69a17161c1b6847b0902327e3bb913a98ff45dc55342ef85de056a467c361071506d646781b5188e00a48af8ad0836b233c1598c9f050e06d45f282c92046300c8e98e6e836b233c64f828703f6202c12d81b5054a0bc41b68fdd07020df41b481fb179e265c4c98c0b1856309481185870b2614d425e857f0f461e943d388510fbe1e0c3ed8fd50ede1ccc398912d0e46199433586cf0da205c435c8313021a42cc09384e102b61eec801851285e30e0472d41b5919e327c685825b050e06d4885420d97ae2f742c986d91ce214d425e81310a2906d61be825b050e07ec40583690e2a0db40148bcf132a265c4cc899318162e7c8118587064a1e8c3d287a705e23f543b7866523d231fc04f80a1014a200c0b88c25021a047c2bf87230e4a1ae435a863f041a030c79991eb0369083604f859702fe049c7b481590896037c04e8357041947ae260812905421cd2685c8cf1a16327a78fc84f1e3e1d2c0db8b88a3b33f942c3897a9a17096c1438d0b2215473e365906ea2172f3c6158b9f20460e3c7384f1f9086213c428874b1ce206dc5ee4d0b9a1638d6365858523fd342e1a8837d04b60a1c0fd880b06d20db45e78c0b184a2e7c81185870afe0c943d187a50f521e9c3ca87831faa1e043b7912d0e4605c4359811f05be00a424291d899c3470c71a82dc993f233c0148ad306fa45948858aa6919f0db40148b3314fa2cd41b488cf22ca2c0c7ee837707161e943d487a71faa1e043b78f1e919f00a453e8b3306d22cd4579837b22ca2c0c8f590d307162c5c3d1858710a239c45969201166600a453e836922ca2c0c8698b1723d62cd4579837b07161e8c4288c9f1642165439886d30e6617ec33187a70ede1ea43af87a51faa161c192871511a223341b684d10afe482c39286b90c7e) (ReplayFast.packedGroup 6 0x16f6170804705bd118e0b38ce08183006c00880c0859300ec891420d8b06120c2b784fe836b0cbc423409386fe0c1410640818ad205fa014c36d012602040da82a506621d341bf8029059216f41bf833105920a9475d8f1d0dda00644a0832f0622021403e8c5b04bd0b2600b893d1fd60214197807d18b508361338f5504bd024e049808100fa0a045f1802915a20d845d6832506e60e143d4875f0f4621445d689cf13960a040da820d188e161c1518e7118ae30c462084db1ed21e82106c02915a230740548f49093a30c2049c07d010200a434a869f036a0e0c1b6828101260cbc19a87a30f521e9c428875f0ede083454b8911122a2e7c5d790d30b2a0ddc5cc87330b0e0a8c62b875b013e05c4240810d0ad63f1c0ac420d81020a04049832f066a1e9c3b787a90ebe1e947ea87a310a20d8c34d86950d3e0acc1b9877321a6083423182c913a227546198c0321be02342508de11bf637f46ff870d0dee187c31086431bf2380429d86da88c7161c7a682a3036a0e0c1b68281005239c423185950e621ccc367878d0bbe1c04393817f024e05640868171013e1d6e3ae80fa8e4f0e0c1b682610e4e0d742b98d0a8bbf1d6c2ef478d8ad6120404f8f490ebb122c079475b82e636fc6ca848b1bc1177e1c1817f04ce036c04285de88c70a8c2c381b5132a1e5c5d48c2a841b302c60f85951ce21cc460b86cf0f1a049c231815902be152c8aa4093810200a4344869f036a0db41408aa7128224f45c48be5179e46945e285870546024c38086f70eb6140c73886d9041a216440191050ebe027c0468c570eba3d223adc2a3127a25040148aa7036a2f74405875a812700a45538bcf234a2f14193893d036a0e0c1b680931bc2316c6f3848b1b2a09840bd872706b9202e0b9880a8f1b165c4bb81b5070605fc4bd80c30a9603e42508bec8ee706d401488b3115e31fc55f8ad30cd2198c2ca8e710e622b2c369878d156e161c15187731753315c405c4db1ed11e3601488ad11620db42c0849d0e4a1c8c07d80f90bae027c053809101961fac401873d23be0444562475d9c16122c6cf44db840e02d4883446389b6118c19a90d30f461e9c60f8bed10a21dbc738815f182e14c42a091cd1821136e1b68029154e2adc5588363066a160425387a50f521e9c7ea875f0ede1c8c07d91bd02be136c04f88031589118e5e28bb901524714231875d17ae1dbc36585850246057c7eb877f8a762f72397c2130e41024e0da8bcf234a2f141518dbf010a036c014875b026236bc72c808d01260a8c25b80851dbe01ac2448edc81272f1483c80a91c3d02060498331010108263868df8810302045d68029012608245f18fcd0f4e1dbc3d487810ebe1e8c428837300fa2b4437b870d0e02311c618878d0152127407d408180fa024c38586f70e1a1c04014820906da0c6c159880b0efe2ebc5f282c91866300c1b9909f011a12843d48dd70ebe1504040872f18791dfe0148209036a0e0c1b6831b0efe0ddc84f90d30f461ea43d388510ebe1e043b7878d122224545cf8b990b2a161c15187310e66198462b827904f606bc1ab81f303260b94086915f02b20584788850b12f62ea262bc36d1b691e360da838306da0c6c738878d0b2a1cc439986610cc6315c093817302b209e413d810d035e0d5c172819303e5315e0da838322160db44bd8c17137a161c1518c571b6b030c8c080f3023245aa62bc9b913760e0c1b6817f04f209ec2b481af06ae15740fa81f3186e064c2ea82e523ca0434866497b87060db42cb8fbb0a5205fc2b184cf221d1e361c1899513321e5c6058c2b02e60a8c7b4813d18ad1dfe0148209036a24f45c48bcf234a2f14151897b02e636fc3bf878d1bb525ee49e802904121d6c0988ea8901700a445888ad154e2a5c5698c7f157e0d8c1bb83890cc219a433185950f461e943d487a710a23f543af876f1ce21cc456586d3239a2b1477d857f0d721c942da87eb0e6e18fc40a86a10c9e126407c80fb018e032c05387410222477a3d0c02915a2273c4e581b50706165c3b9817f232e30723cbc99918561dcc605475b8eb62f3a3bfc94106d20e0c09e8b2703f2081c7b482a3178a11943c387a08eb700a410481b5070625045ee859702fe030c3b98bc508ca1d6c90347738706165c0bf80db01b20a8c393802702323cba19bc10d02e10bf61d99004812706d4014836d01260a941bf8ebb05fa272c4e78f1d0ee50bf604982fd036a00a419b877f0ee71dcc152874d06fe0db42dec2e1023e04640b387970b7a45ea3cbc0272302081c8f1477f854a1dcc1b186b30efe275c0db87a51faa1c8c2bf90c513591dfe152836d06fe3aec78e477386fe06347ca81730ee50cde04982fd036a00a4152874d127a25041b6837f1d763c7417082df023e04648c08027040e0cda3a6c13b1e310cde1bf835d04ea12140dd808523e90bf60148209852a0a445534093a2a606d4014820905360d5c0498ad1175a2f8c1b98293064a30c484f87a30f521e543af833704ea06bc62382fd05ee310409391d4866f00a456881b5018605ec19b8727854e0d640c88451054647648c040938412454c393880b00520d5c3308c7f054e0aa40c8877f0526024c4eb891513323f341bb85950e99024e14981b50cee0a9c15483570322430c31581a3230209d433e86870126)) (q (ReplayFast.packedGroup 6 0x34da91fc3eb080a318a91ecd2907ee348a91dc51f1c6148e691c83f307fe34da91ccd4b07da34e2919c71b246548de2a58524a46b33f40318d4aa467184433c52318e361c640c5839b0bda172a917c5d709ae11541d5522d8bee17e467d522b9aa235041f78c6a9a8f174c2e88d46a45301a4706522785963822000c3e908aa17641e88001075d17761699076833742642348846806b00d42ee819a8ee70b543b9522584661dda40ec45d0066207484e4f799ef2135c7b54f3586ee164c79a81b69b23364478950b78b1e42dc7895223832a0cb477e52218ade159427b52118b1e484290fc58309ed487641486e9219d1e4e14e8792a437163c1b183770b421fcc3fa87ff10a23f543a58f130e460e2436786b306361c427e3d09f032a014a78dc7e10d7a3c6a459c8b31f8d48661be8764a20b1b2c8824ddb8b1e376a748c37d1d213f761b68fdc9d3f0fa474f521786da46448da82e4a42b150c29f8bb49ec70dec5734ef583c6072c7b14dcd9dea37327c8c6e90a493b262c78ec90b3d3a361bb837506e62bda73bcdef07fe380a127c24f1cee3a341288e7e849f093c7c88f5a9ecf0da43914e8b89da0b8271fcf2113c9362e12d80e501c203a46c54d8581e203bc6c24e158c32172a6ccce8b1f09363671f8d8d1b3203ac70a4a418a862902105c20b0c79377e7b38e8b01e236626eecddd07da377a87ad14721753e7e7cf8f8d1bae07c47b843c1a1ea0f02745cf671d15484e8ef91e39bde478c70143e38b6e0f8a6c6c0e101ca363285bd0b710b5484628685a09d933b243f9520f850e2aaa906c58f1e25482e146829315014826147829513e947268e48f6ea40f0d441a482dea40b163c1bb903ea40711a419a51e9831647a2900c54d08810b3e18182cf1a2e31648ffc1dd19e947d61bb90349b8b37148fa51fd86ae0a948b351f9802a0a9c08e90a290070db44015139899644e28fbc07f02bd47ae2038faa9b8b47dc0f581ef1a55097612e8dc4a3bf477c7d783ef1f7147a60c78242a3c70fb46fa51df87f6101c7d251d98af615e45e051d78afa15e44d841b786c606da8e9c5e70cbd473e29f8a32a2ab0db48c891b522a93e7e7cf81eb03da380a7cfcde303de3e7a8e6c16b1fca46428e4cdd503b23d628b9d173145d47162be857917b146f61bb8fdea34727d45058285147543d602590f4a32f36246e780ef1bc11d962c787649b9b3c147ad81cf1bad097612e8dcd03ae07b46e34dcd84ba37340e98de4a31f1c04172517f86da46d417082df0316464277acef51b96072c6e04ef583c2075477a51798b0e11ea89cc2a7227145de3bb84fea29b15f42bd8a52a27f44fc14a828b15f144fe516828913f93d961b5914c9e670a1479943bf8bca0efa78ac06b1c193bde01f90ea859f0b3c89f4dc382e6042a6dbcdc31e2a3bdc0e881e91b6d3c566e181f103b636da77bcdbb03ba3bb26e1cdc31dee07340f28db69def3d840e78de49b873c5477b81d91b853d067a08f6503a207a46e54f659b82077477a4f419e82380c0e78f64a1eb0dac022804921e93d761ab834d05c937168bb8f531eba07c46e25177a2ee37640ed8dcea2ef07740ec8f72a2e727fc14289e884a744ec129516d8afa15ec5e3516b86da3fae7f5917306b942de3e585a09ecf03940748df884a742dc53c829113f5093e129824f1ecd44ee14a913a9f2309547c8516583623d7a7efc3631fbe47428afcfd51e4145762be857b0af2304a8aac171004e158c08551539db2375c0a28eb2a28b1f2c2d1513b85120a3c4ef4a418a7e2902896c36106c627ca887c54300fe12ac20850dfa35a0cd2869c58b0a21433653c83691609006e00d9144a16f0a2c14189e48f1b1b0c3c642598506096280cd01902fd09660fd8258a13f1ddc792907705d5419e0b384fea0330c2c1ae4db59b6a2dea7ddc58509f10c2e1858fba8fe30dcc3f84c7f802631fa6cdc1ab003a16ec15848b39b3607c44594fc79cbe3a240f48d9a9f77041c356c6ad056112be2ca80cd095d1eb63d68e709f430dbc8b64f958b0a0dbc05c90b69eeb165c8424f4d9cd63c9483b81ad1cc60832161d0c9007a0074092422586be0b0a0fec1fd01420892797c04704813c7e0868193057d3bee3f08c249dbb0d8c3924ea98dc213342924e6d8dc21b943294e69899e042c1ac85748d5718543554e0b822e09f22f7c65b0bdd12be3378494856b004c25742218f060d1c15a82208d4f1a9c3664e01853a0dcc4238fa105f11fc618e87f09bff008c00e80dc8d5f1abc26782b09bfb0a741604de786ee3d3a358c6f50dfe1ac2157c719055e0d723c8c6bd0afe045c3c84ddb8b2616546154db5863a2eb26cfc5971b3d1256223849d09291e4e09887929b3f15248424d0b813e46625d7c37306ee2eba670c60b0b9531fe00880dc98af0e048d14c3d8fc230f25d4c4fb13a3132c26482b092f706bc17b479386f61b648338e708ee305843b88792922b010c85c4911896e463a459c1e51cd1216617e856f20891fc642c87f0915f18348ae48599f420e12423c3730711202e33091668b53012c2d447a18f422cfc1948b888f430c7c1918b4e8f2f005400e80848f1b1b1c2e54773808638b23aec3a1073613da06fce451bc2037c742472786c2088236dceb102a63752310c1bf20c1187e1b082248bbf3a2c72680df1bf1) (ReplayFast.packedGroup 6 0x31dc85d80330a35336634c870f007e16640478cc11a42076c3d98cf8999b003434c870f007e16640478cc10bee1732660cd2b1b7e053c66c45998e1e14c434c85670ae213dc6608ccd1ae2166466c4d71829e34aa666ccd7198616640a48cd89983389c6608ccc9a1336fc6694ccd879e019c66681d70d3e333a660c70f1a8e17dc006909100a932a659391408e1f0034660904b20de1c3c6948d7103e2076c0f68c6919fe345430b86972232092c6b58d6d21ea32a2246c48d0abd1c3e837904b19821bd469981f103b631cc3878d08a0df330434c92631ad1412e3868cc10dee35c266bc03f05a61e5c0924cc199ae1c346604e53801a188a35fc5d30d46188c4078ffd105a429c1d883ab0d7e49946364cc199ae1a646b48cc118d207bc34f8d149adf203c85d4cd78c021a641e4800d1ca635bc6b48d290ba6076c3118cff101a1ee418b8cd7209607c49148c68a097166421f4d6f9ade1a6434f8d2b1a2e37140e9870f1a0135be72986990ba61804006904b03b6188c40687b9062e35bc34f8dc4a0971a7c6868dc503ae10cc9148cf682cb058c0b2800e9adf412c6b74e539a421a646a0869f03da343a6b7c70f199934fe0f88d2e998300fc69f85d30c0200342b38571011e13dc6b78623101e20347fe87b924c20c5c6608e5319ad3c8e6568d4300ba3c8a828cc6d0d2e3162825c03f0866412a420c0471081394669681f118d91c3e01f8433224511fe31485ca801b394423f800d07ce1c3c2dc92569a9f15cc2b3847d047e11ea387c70f1ca2011c85c83591cc235fc837470f9ca211fc00685670ae21c3c2d490fd1a9d1c3e1a7856706b215c4365870f09f53946728847f001a0f9c9158cc98eee16a466483e09ca3003423f903707ce39441f05037a47e318c1f68c5e9ca3003423f83e7206e318c1f68e5118bd40de00683e7080e0fec69b8e518eee16a4664c2fb0b712bc66648c6507f6352a2d9c09907c116c66a88d4107d2357a006c3e7001a3c542d844ed86b60d3c0d281ab0bce091a006caf119c20f9c2d98d4107c216e47069039013235cc00685d71aee13b40158d689c1b33840c585ed10373854057d26b1a0102662b9856720724894240400d8b6633845788d41246218446ba856d073a062c2b3871b0ae617b43558d791c2a34042f88777041e0f9c2dc83e10b52414404c8d73191a18cc0578d69005600346bb402b9afe4962006c02b030a134422882b3001902be2d98ce115e235042f683e70132323401592310c2235d48288d730c661ddc0c58e151a0206142b6839d0ace1c6c2b986ab1af216e426883e108a217c42d482b3041e13b46bb800d8d461b0403f882b105e1cdc3a8800d015d16ce57883e7081a103c2d981f103ba206c8438cf890370e741e4871b0ae615b42b3818b00961ddc2f685a924620f842dc820f1c2a1aac159861108a213449228cf71a123414728907f1a0e206c35190368b672bc41e483e70b6634fc37f8d468b6716a42dc86cb24bd16c65788ce107ce31ac62f85a90b7216c42e886cb18e116c65788c5f031617b470a8c5507ce16e426883e108a216a41598777041e338463592410b6216cc7068c65081231a42768c710d8220bc40c864f21c5383692085b315e2317c0c585ed1c2a31541f385b909a216a41598ce118d6383440d883103b61b0462d82d518e149060c58af118be17b470a8c55030a48c43088c6f0ada0e742b3871b0ae61aac63985f107ce16e40258ce118d6490463290511c1a31b440c86330ed21a8c6388d7f1ca2316c2768c4f02aa31a2920c18507ce16e426892310be216a4159840918d213b463886a30d8220ac39b863321c731b40eb903918b13836918861118de0f842288777041e414483f8c6c95e30e7438d835b0ae61c642b683550ace0d640c583932486174c20392411c2a1aac2e585f10c223834027807300de01ac1ed8c51063209fc6268c5518e631bc17a8255030a2bc45768af70372198c36890e29c1b490c203818b248238541f3840307fe383462a81850e321c6c1ce85cb0c2231bc2b685670ae61aac6398c6518d217c42e9839307be4054628850305ea49bc0ed8c5b0e0e31c435186df106e42cc319869718d949be62a81d718b1490692183ff0806101c1f3830f1e2a3192187c5eb0bce16dc2e9839306aa0d641738e17009e01cc03a806b18a231546348c6d18e231342fc925d18de18cc12a926d18e61bec1879240a4db061435182f50b6a49a63be81b8a48733849218c6b07ce3c52670c18b0bc63382921c40508020f9c6af8d6924860f7c93490cf1a021a7c935c1d51a2d4976345925ca4d31bec1aa8359210e0c62921c3df2485490638c86152481490e9218d2aa1e700b411c4e158e361c641ce8e148c97205c879864aa4cf15f490d52658c82001c8594e8b8b7213bc74552638dea35e2186c7190c2e0c34375526187da0352853c5d3080e429a92fc5cf0ba235f46b290511aad497638d835b06aa184411d82750cf1496e3868d68a4b3054c66152578e12353a670c71b0e320e746705255808608cc83652538ba6173c34a8d42a4a3055c0a88cc0a49f0554627524d83b6340a925c15719fd492674585b8a48f11741d7524599fa33e467d90511a05490e0a58cd8a4831474375523f87f6101c69b4d4fa47e31a46a783ef1a7d48fe91f8c5f07f2))) (q (q (ReplayFast.packedGroup 6 0x7b401bcc65011e349a001c68d0bc60004342802b0792003438d835b0e320d542b38571031635843418d630bfa18cc00185cb0c1218346b38cfd246a00dc64491630466344c13b825103aa074c6328d270b4e023c7308ca71aca32f427f848f203d00de0c285d9072a2fac3d887b90e6e426c3518d5d0e063592001c001005635843418d630c661a142ec85e3001a0064242820f000620fc004cc8908ba3fe45f54003800200ac34180030e16349a001cd1300420d6c1aa81eb03a6319467e85a704f640b2000c0090d061a14000845508ae000c6b9823f1919000e004867d006d0006004867d00121a140068689006e35cc68b80011956014468081d50b4e31aa000c5d900ba122407484b11d3e1f5c3ea8003102e3ff43dc87530002034c2d582830c9d00de00486890d0a00342fb85d3095a00dc259d09119b100de2fb800d195a00dc64e861303de07b46268ca121f63c446588c9709660c5a256c051095a33d40f785a718a912b60ee81d70b4e3162233c2690c2619e2125c05d0912038c7524037995632740eb8c9a80131a140068009006e35ec11f8c910d1a35d4030c5f708cd00de0048685001a176422a803718de00b41d78ffd101e018434d8d1b03d607546978d051cc23bcc663814519b501866ba85f7229500de34284550bb218fc004802b1a9e00342b9856d0ace15c401b8d750d42169c80e8cd90f763ff45f58cc1192100de006871b0e32062c2f1847f0912169c65740098056353c34283c91026121c006871b0e32159c2b8818b00c208fc2f3865f046a083c00480370ca6255c4b8843d08ae31f40f68c811082023c27f8599192613744c740378d0a121c11f802b1a9e08d438d85e70cbe083c004800d0b8a00dc22b8c7d03da07bc0eb8c81189631ec420808f007e185c2cc8c9303563254060c2b3233500de3428487047e00ac6a782350e36179c32f820f0012174c1e4800d17d210f401b83af1ffa0302004cc8d1a2e03bc0044037846a179c11f8037006631dc6698c7d108207b464040c1890e17f400687bb07a2013c1e740618056353c34288130bfa003435080c10b6e20fc0308d7308ce323a030c4870d0a00ac6a783c9001a176422a8c0f17d225ac21c843d0a6200fc03081a90f76083c40b907e8183121c2fe86850056353c1e48395001a1c6c38c818b0496176422a8633181e2fa44b58c0d12e210e421e85cb0a6217ac25680610f76205c7fe864f0756083c3258c9301820f3a030c6330bb2121c2fe839500020f441e687b100c2164c40f87370ce61b44261837d09d512b631984550bb2121c2fe839517d61ec43da87b9103e1cdc3ec83cd0ce61b44256837d0afa1d92125c4870d0a00ac6a783c9001a35cc4138c8f08ae417c5f487b1087a1ee466c8f29195a092c6814827890e17f40158d4f001a010c119906d1e45204e243800d0e361c640c585e31026351c2e54813890e18342f1800d0e360d6c38c83550316189c23f845508ae1a346818c8f107e346413b825116151a164098d410d0a1a346a14685805634e43428d45090e1a146a285fd001a267c41387c107a2013c02b8c848d0b328c31f88131a82178c38d835b0e320d3c0c586070b9600640d48d090d0a091a684c8131a82178c38c871b0c0e014467c9061107e343c0ea8c85879e317a4cfc8131a82178c0158d391a9e003438d8719031611fc22c8c85107e343c4cf85f10c0e18346a28cf90c6642aa4cfc71b0e32172c830899f0c821a0c6a285fd0ce60934128902d19f111fe5f4897108fd328e4098d410bc600ac69c800d194612246b887bd0fb234246a48d0f107e32126b8c71b0e323ca480d8cf91a8a416c6a3c63112ad342641190950d063512409c02b1a72353c00685f71a12328c66c87c11026351c68782352296350a6a4c45901c612c211ac71b0bce08d432f4d47801a07b40f78d2118be023c6a386229a1317dc0068d711a1e07b40f781d71a42317c67c803f00ca023c8548d471a92188c40687b9062e34226b8cd710bee00342d38c5f00ae424c3e0881324a6188a6b8c02b1a72121c2448d451946014467c81dd0b4e317a66cc05d0912424a669c71b0e32062c11f85e708fe3232662c6411fa53306119907897d700cc923470fa17e323a2ccc45508ae331411f8c768a3718c48a8402b8e1e1a6428d859918d600ac34c85991a82146c635870f1aee42843d887b91e6e35e40ab86f71a5516662fb851b0e1e00342cc8c5f03ba07bc67c8d0f0d161a5c6a28d43217620343dc8f3700aa35243ab8cd28b3316642fb86990e1e14c41e4851b087e1c645f58cc10bd635fc666c2d51da21b32660c6990e1e146c29883c9087e17dc2cc8beb0ba6003466085e70d2e21046668c71189e1edc06a4ccd83de054c65b4cc18e1e14c434c851b079210fc2fb859917d60e54006869f198231c40f78d1c9983135c84686f70d7e31ca628cc6d03de34625f5cdc518b61a5c7288beb211a34c25f5c531001a15cc2b385eb1afe20fc7688cb909062fac64045998d321c3c29883c90a3610fc00685730ace0c6c0f881db03da371462f8c5520a21a5c2cc85eb1afe20fc7688c4f0906312c5f5c4d908ba2faa2ccc31b0a62053c62887570e21146e3878699001a00fc2cc85eb1afe023c0d48cc119b2174c6668cb903b607b465a8cb70d2e44641198cc5198e) (ReplayFast.packedGroup 6 0x1c6c1ad871906aa159c2b8818b1ae63504635823f0bce08d46468e150b96345c22b8d010c2235d413b82511612108c1ea81d31ad22c546958535018213dc58940078126001a058c18b1c2a17ac867861907ca3b1c2b6857121d21d3a01bc4230115001e01b839d0012003438d8719031631ac6378c5f0b9e18441c984550b9617ac63880b11896034c8a5880f101a3ff441a8239245e03541d5800718d2313c32585af04da31540eb8c59046641dc16981db18b509b630890cf00ea0ba41f285030a3a1b7c63940d398d617e42fa8c5518e601d441d90a91b8902c622a85cf20be1ed47fe8819101e188c2d585f90c9e315410d80751076316201bc009001a024c6358c5f0be602c462c80371896417c7fe880f229500de0048c5f08aa198424c8d4f001a0d6c1aa883f24aa16dc2f58c4d18e2122c01b8be918d2152c1f2807518aa09fc7e540b18012198431f849905021a82049c06b079d02262458d48806f0c3c91740098002002401b80930112034c6a8408999c2318c21a8088812700dc00480010126354438580b0834317c430386090c1a35546ac8cfb0c661a8c0c2873681630004691869d03d63442049c4ad001200dc6708d1700f237140ea83b11a0100de00481a1006e1a1c6a24037834200240588001012600dc6aa8d2303da0c1a049c093006f00dc3438c6e8127024c2e78001001a318c1368ffd101e188c2fa922d21f63562058c1a10012000405886871aa90c1e3458d10816306840048093001a02c4060845b1b02173c18381dd1a090c1e86782e9060e360c2fa86a30c4642344068d6d106a106c36f85031051116e34583b108a707bc8ff40b183420024229841b016234fa229c1a10012114c3458d6d02ae34ba229c61d00f237120d0c0090c3a0684229845b1b8a12b634f800888b7116c22985f30126173c00684ad101e3ff426180c1076213b462f8c7117d6035462584eb189d13b60608ffd0126173c00681dd19f2341c5f580d518f632d4275c2330bb9030638c85eb1afe0302261cc59076247fa256c0930b9e394a22dc4530be6024c2e78001001a34dc6888c6308b61edc0068beb190e08cc3b990771aae0b4c06a8cba88b707c46914453800200dc34f8d10861f3ff46b74089807e15b41aa90eb0112019c0bf41a18012068401b830f03de317a1d8c56d0ae21864867807521d20c1c80883e5083614a2187c009034217cc04985cf0c7e003440e83b103de312c3b98c710f6e0e4c2f9800d01aa313c420830f09ae1afc63981d71ff63152187cc6908360c3a1d8c281050718746e2426d800234dc00685670ae2023c6ab80d51976335c01784f683430004049800d0b9e34dc40e8c8703ae07bc67d877b18c5024e000800d012634dc6a985e70d2e34443478d510342318c01f81ab056607b4691808f05a6355c0018cba83431a3c6a88697031307bc6884093831633840498d730bce1a5c70a8d171a020754069c03718d502c6843925c812702c434b803718da0d3c1ac8e5103ba340c41c8093219d02c60c580b11c2a179c843841f18a102c60588cf503ba00dc82840b183ae07bc62a8037883e3c52004c0010316353c6a58ce11abe00246b085e7046a385468981d719f900260048d390002352c6708d5f0ba6003401b8d270162358c85d880f1ffa2fac644823303da344a058c0011a9633846af80370162349a01bc0011a9633846af80371aca00241078d390ba63124006871301a633f4867807521d20ba41838cd51ace1a8c2fa81891ac620ec6898623101a20d436f85030a1641d46ae842303de31920c4c5f50d46174c1c9863321761b74407880d0e561ca440b8ffd216620d483f864d030e001c0c486df08a6116c38e826d0761034e0008d4b006e35940048d3901a606846708d5f03ba1fbc63240d399c2357c2fc81850ba60e4c1ce800d0e3615cc38c856d0ace062c35588410b96359c65e86110d4603547e88d62806f00046a58ce11abe1c640c585eb1afe385401b80c18e0e333201bccfd03b6349a004c0011a9633846af8d4f001a0024644805d1ac234e42e98beb1ffa203c01b8d272176358c058c1ed03e2076c6898c65223233f202ec71b23a500de69c85d317d63ff440786f71ace00ae2fa8622801334e4006804320ee06a415985eb1aca00241698cbd0e7e1a8c37b8d66801300046a58ce11abe353c06040038ba6035439f8ffd0b5a453a000c00d0056353c34280010006357c2fb85d3006e359402e80090162322483b80c105a632f43db92608183349c0f881ed18ca330468940b18056353c34280010006357c01b8d6500ba35842fb800d0ba61edc5f5405d801a08fc2f382351a2607bc0f681d718ca349c67e803f21f621042768d67018232f2004c20f0d0a00ac00080031abe174c0068d6100ba358c3198009000200ac0018d5f008608cc68981ef03ae31943d98cfc80bb000401586850006357c2e985f7001a017464482331a2607bc0f681d718ca349c67e90fb0c26359c7888cd50c46422418b405d800200ac6b0820f0d0a000c6af85d3001a1c6c1ad834f013e00cc22e8beb048e1ed4233875119fa077463285a7194e024405840378ba6003438d85eb00ba344c11a883f1ac2322422e8beb0f6a2064069820f20fe358c2338cfd03ba076c01b40d38bd606a47e2803f1a4e07c4632405d83de)) (q (ReplayFast.packedGroup 6 0x10c42178d730096023c42084fb0cb60c02025c02b000200dc21880071ae640e468b842f093248c42d485ed0eee0e6c38d87191a56074c680905b0c2e09c48148300806f0234015c00700020174025802b006e338470690391ae500de00092311aa6354481c860d1a22075467d402b8096000402e80070056354c81c81888057022424c8001006e16cc04c841500560c0201bc18b000217b470a861d006e012e000805d000e17b40c58c6d18c640e4025408980ba00042f6818b0112024c631804b99c2012a049c08900ba00040498e0d1a2207ac69140938506022602e8007000217b40c590391aa634b46708e15249a35ca02ec007000248c402e903918da02246968e5103b235cc3068d028113000424c8099060216cc2a6802a80bb0f2424c8001246216a42f685670ae201743068089088216e46e282d500110226000923100ba1834058405d800248c400680890182024c02e8d1719ea181c68d848723e63ca473087bd196e1f640a984b11a2a1144069405d801a0004918808901820354303805c81ab024c02b8001246217c400681d51a02341424381eb07a233dc3de8e610fb232d47f1815308a233fc069c42d07c103061ad835518b23154635860704ee31bc24382510c4e2c2a01bc0370b51024e00380f101da346411f8c7c8113187400085a9006e49ba025cc5918d6385406a40078112001c049804b18d6316406a8093000218fc04484990bda0e6c38d871920b61a82058c70d1b89012e000804b0b4e36fc1aa8f54812700040448007246217c40068ce10c0e18340498431011902be2448487195d024e6318c5918de3154319848704a242bc79440898932000404c83010b52489440140078c7e126400092310b5217b41cd871b0ae615b42b3818b00f2001c04485b30132189c180844100561aac814408989320004918808919c218443504089800248c43128001093248c42d4800d0d42184c30780370ada15c42928079093211046b48d171aa235e40788507148500ae00085ed0096159c2b88ffe8013210427d400780f212640008007085a10540158001246200243098007085a16a401b8001246200243098007085a02ba01bc07906b60d546e281ef059d00260008007082a10b403c8499001200ae04c9201060100260008007093210b431f86a0800f3324000c0090932001c03c800119c200ac30c8075210e0f942a584428057001c0008ce10056114c057402b80560004670800700f2002424c8d4f001a00dc6a08d01005a176422a8185075e1ec40ec8d2b018235dc3448d75012617fc0444093995634041ad83551aea09fc12a848b162102266a085d90726126403780891aea18cc39b86a31af2185437d84f0811309ac9194037800e00dc0ee8cf8806f00240158007001a43cc7fe880f03ba452c2f986891a0900ae0008ce1000e02246b9802b03ba340a015c089000200ac6bd8075107600da015c0370112350c004800119c235cc2f980070316024c6818e150bd635f48468d6b00ea433c30c88390056115c6478043001a08cc0d283e50566147c28e8e2105a602c2049c089000233846b981dd000d0226015800119c2002424c8d4f031608fc2f382351c2a022422b80d3191902260c580010bce385400484991a9e08d467082391a8100ae00484991a9e00ac6a18235006d00ae0008ce1000e002424c8d4f031600ac6b985e7046a206a02ec1d51a0100ae003802d00f2000467080090932017422185d320923ff44078007001212646a7800d006e07c411a8d2d0df600ac002405d8002338400380090932353c01b82351ae607748438d02806f00dc0008ce1000e062c68b8d1903ba179c70a8cf4806f0004670839d000e002424c8d4f0e32062c0f781d51ae6340402e86190ca5000600380090932353c00080371aa202246a98235031102260008d37006e35440048007001a1c6c8798ffd03de07744078d1119f6119c85d8d54806f001c0008d37005a01e400484991a9e003438d87190316178c3468d530bb211541d787b5103200dc107907f1aaa181c2e58ff512a100de0008d3700121a346a98455000e00b400685d9075e1ec42f183930e361c640c58e57090a00642e5860d034233ec6ab81d905aa348a003c0090932353c000800d0e361c640c580070bc6338469b8c630d1a354c22a86831aaa11fc2d38306800f00040038c631aa200fc01b826d190e021400080931aa601940448ca484db09b401b40898012000469b800d20be1ed43ec80890d12355201bc0011aa234447138036860f122c6524093800234dc2e980090932353c006823f046a01746438d11041e00cc22b905f0f6a3ff43a8880f1f92329401b80511aaa17cc311403783ae33ea003c0090932353c0c58007012600dc63685e7046a385493740d583ae315201bc06b01aa0c1c01b870e84db002424c8d4f198102c60018598806f03541368037060e174c004905f1ffa203c035800d0c4617e40588d02860f0e7400484991a9e1c6c38c818b0bce08d470a85cb0c22346c0eb8d0484db0e7438d87190316350c6a285e70c22172a06ac0090932353c0c580d51a86179c11a8e150473343c0eb8cf881ab00342f980090ba6188c4078ffd20be01ac24c8d4f03161c3c11f85e7046a3854069cc7d03ae31ea01bc06b007e00da049c007073a002424c8d4f001a) (q (ReplayFast.packedGroup 6 0x13561cf839b0d0e19f48bc44d38afa1c941b18369114d130e18d805a897f16342ce44ad8002090a242d037245511fe1cf839b0b0e02fc23e44738b0a1d72233c1511d31116e1b1903c88a70d7c195884688770fec6f644298b3a1f243fc442788d20e2220dc49b0b410fbe2be857b13010fae2c184fe87c321a425188ee876324bc251887084a3126c4414099912601f40108019010a250414a80990652273c1b1825107620e143d3876f02c214c401589630c623f6a1e8c1610ede1e9c1c443b186ee275a1d7c32b07110b561cf839b0cb60b52128c2510b0a0f42128c10d07360e8404c8117135a0ec427f8941065609441ce802100320e6c2a6870712c6021c1d742518132045c4d6801900420944043810d0a9a0ec2128c893021a09441d883d084a30f44086839d07360e842c2854d0a9213fc4b189bd0e0601fc1288df687a326b408b809887630e6c1d08fba875f37741fd84071f2d0eae1b18ef087230d9c3b087e0861f0d8c8ed42ed86ee1d9216ac587017e120a167c4a90b4109c6138853f136109c61d0855c8473049c0a2817f018603d2069d0330b3500964a08587124e21c4254802502de034a012c9410b0a24d429f802b123e16142c389271282251c497858d0c62111c49a885f0aee16743fa87c70fb63f54012823908ba1c7a11cc02b073a0e441cd8faf08be137c7d285f70c8a190425f910c804b15dc4a0802b123e251c497858d0b3a1fd43e387f30c62161c49384470e2a161449a885f073a0e441cd86b90d7a1ad447280251f5e117c7d285f7198a188a012c5770ace15842e48021004a134c26e855f239a32fa069c39b0b0a24d40698c83191613640b58c7481a7161c493892f088e25042c684a9128e1c542c289350aee0e6c0b580d30a7e1fcc72584d50abd08d6042843a801b00347c041a1924e0e9449a402b83420e741cd802b046a1a6411c426da106138211cd1df07f2103c2028fa6846b00ac34c826d073a0e6c11c83eb07ee37c2015c02b046909b61ce839b23c509461e58998847337ac2018df6846b0e741cd82351bde37d41f48df8846b0e741cd823507ea10047d24235873a0e6c7d583ef1f69074e1ce83a11f2100ae015839d0736074a0ecc4071bd1074e0e98deb07e237b20e9c3fd07d637ca015c405005506861f380210032021a0c4c5430b45035614b887c81a71684060c58d0b1e2692058c4a312e10266449802911f5023e29f89b680bb126428d404b8a7e256201bc53912b900ae1ce839b08160fe47d1400d9f26143c76c4009a0be0ffc3db40078bea100c2e640059c0637040f18dd680030004002802b006e349c00384d106020264689800903da357a004c02b000a000400384d10602026468980371a4e48c430681d319f9001e0158005006e349c0048d5d000248c42b6835506b215c40038d5f19c2182430685250622053c0aa8cd502ae32f48458c64800f00ac00280371a4e00246ae80071afe055465e40078056001401b8d270012357400092310b520acc0068d650ba2012c6b1805d217607b40038d6080bb00140158001246216a41598d650ba200dc693880f105a1b043518d670c2e076c67e4037801200042d485ed0eee159c2b882d5108200da025c6110c26183c6a592350096359a015c0b1011e01740158d7f00124944927408f80ba00042d4802b05aa35fc65c808f01630004215808c811f054c62d405d805600042d486cb001200042d4802b05aa34a46bf85b908564944634402b80021ddc004802b0bda21042b38571006f13ec7d0830080570024000802b0b7210ac2148037000200ac2dc842908560024918805d18b6076c62a86170e210176000802b0b7210a4004923103e2023c388402b8012000491885a905660034268805d085610a4209802b18b634ac6948d311a46174402b804b011e34ca049c05519a100ae000805d085210ac91880930c2e00ac0f880b08057002401540938002017421485a9001240a202ec0010b520024918808d00ba00dc0499029011a07c400092310c2e02c60ed8c548127023401b8c5b2052023e30b81dd19ed01760008473011a002491885f1001a338430386090c1a017462d8d231a5a34a46978d3319ee0e543198f37030a1eec69885d70d4642ca02ec35906aa1824306831100ba15b42b8852518aa31cc6318c6905da141c5c7405d8c1a076492540379a5600ae6b4815718d5002600085a9069e0d643868009084e3a2a004c02b000a00246af402b8e1a00042d4834f06b210b43cd92488013001437f8d650c3a1c3400085a90bda0d3c1ac86b305c213bc180905301323712003d0391a250016000802b000a10bc0464005806e001c00092310012001430b808f20720172002c009000a00dc30e8001205216a2047cd0303b634b2004c005005600042f685670ae2023c0044005800217b400287770b7200dc30e84990602026438d839b0e32416c8cf40899a22347c2838d14800b12640008301013216e401b861d0eee467c24c8001060202642f6802b20a600dc0028d1503ae33fa002c0010bda00ac29692310c1e12641808099006e001c2f88777001a0014047805d80ba34340ed8cf480bb075c0f68cf6800b001432d8d7c800b1744311865b101a354c68180050f72018c84d404b8d46426c83286c0806f00ac00380010bda1ddc2b38571006e) (ReplayFast.packedGroup 6 0x1c04a8089011a3162044c1e90111025634f80068113000402ec69f19bd001e044800700ba0252060d04f070d02260468095000e000404440958e160254057c08d18d502563858007000233b40e78d00811f00042ea85d119e1022662981d118a901760f4800103ba3372003c0070e1601743448d170e1a184c10c8d131a2a10242b68571193a023c7888d11199e149c88a405d8e16001c044831b00ba421c0578d5f1aea35440e9848718d6030404a8251195502be385800700ba421c044831b000202bc0298d4b1ac607a463282c90342146c06040af8e16001c02e908701120c6c00081d303de17dc11a8095015e09c46298c4d0baa12ca138c00103d23264128c0e7147d085e0008216846b00040608487042f33bc0f48c6e83df00042b9856d0ace15c463181e91fdd074e16480c1034202bc1838d54834301a4403826720190306000835b0ae60d3c2b38bf717ea2ecc34a919915660ddc2408aad070e2fa404cd15f0f4901760008d1719be023c68881e918b243ec386805c811f01d4414856d0ae243a485481a08113022484392390b610226843869115e2357c63583f51aa1001e00380891e721c2c0038089013201a40f1808e813301040008ced0002075c8918cdc81130a0400380890e1600040e980c100a633b404c8c52818303040f1800103dd074e00081d31c56085c0f7cced03de314a10bc217191a07a462541d38002074a10cc71b0c2609cc33c41d383a607bc67682191ae5074e0008c53043231b20d0c70d0a51026620680f113cd0226000835b069e090471584ac800f1c2c000800719da022404c80c183c231aa04cc35b05020d3c000824119da0b24047c1cb1a01022638580071a82357c044870b000e1c340008ced03c231ac0e58d011c5e330c0348d410ace15c46b484f909b22abc10b90bd1919001e04c80b10002078c0eb8cdd1c5e43ec6598cf3000e023a058c1ef0002078c62940998002078c672408f8e1a33aa044c3fd24b501762b8856d0a4a34540448d131a360fc42438bf08097128c1c6404582e213e427d80450bd211bc1e1403786ae0d3416e402b805600dc72684551c9500de22c845d1f5500ae7df8e4f08ae3ec2012c28f066900862c98717097a15e42cd87f310a21f7c398872d0a220d04246401981320094298801908e6008424c8250804302c401080250a620064239804b0056475c04783770b1e16843f987ff10a21d2c78983890d9e0c6c318871080570d8c1af88fe80430094298801908e60094298827123ae0094047804b016214c412886310932486a00cc0190d6602c401285310d9609c4025808f23ae163c8e8884d0f96017200cc6b301620094298839d074214e400c88ff13ba27041af832b0b1e0ddc1c487a310a23c4c3679068803302c401285310afa0d8c8e8884d109e1f2c3a5830f003216242c785c503a6246a00cc0b1004a14c4015839d004200641cd85a10932030411a80368183126401580c10b5a25a2060c37707120cac1f040b1804a14c429c853f127624d44a78e3508e6163c47289470d660d9c2be8723109a1f2c1d885a0804b008400c839b07de21c44a7858f128e15f406087f30fea21447ea83b10162159c2c280250b0e24d449387e10ffa239445382d50a96021c48f81a100fe12e46f642d5929e24ec73889070f3e1762058c3ef128e15f406087f51faa1fcc428894f073e0e6c275893b1ce2241c16a8fe5125e3a4446380b1114e134c790863f124e45e425b891f005617342a740b1870202c4100829702f609ea16ac3ef128e15f406087f51faa1f1c3f9894f0ada0b541ce802100320e7c1cd848489d7251c2be80c10fea3f543e387f3129e0e740108019073e0e6c2cb8fe505aa121645384d31e4218fc4939179096e1a640438485123d0b567f2885106de0b5449385d9052e13ac256809f0c7e3d2c49743ef87de227c4ee857d052a1474060c0c10b3d0fbe1bb83ef113215f41b190990ffe1d2c2d5c32f07110fbe1bb858f07de179c1498361119e116c81e87ab0f96168c24c84ab23ae16ac4b345e7917211fe14a845a87df0a5488087ab0f9642642d1847f07dd116e1bb858f0afa116a02ec53100ba16821d7c35f075d178e3378ec88bbb174c00445d9925e3a44463447f893211fa167c58f059d012e298802b0095173e29f8f3e8b9b16141cf839b074215f41b48f670e4a1acc31f911f09fd17262be8f6688db20f423681df03c6072c7b0446d88da073479645c58b1e162c4e345b386fa19bc0668e8e8b5f1d1439244ad86b612b22ccc3f3081a37aa28dc48f194d13b62bf84bd022e3c6a275cfe5069e0d6c26ac001048107567768efd03aa36ea236cf5303a23dca058c09909aa0fbc26a86610b3202c4275858f23ea40d42d0892709da1fcc2368c570f9e030c24a892e89d721ec275887084a314c4015851b009506860d0891e81631354058825110f502c626a84a9016116b62a5851a8b57153428d45a7824a05c22ccc94f0d0e13544c386830d1219f42cc8295113d16661ce839b0b4e25a421c843d0a62166403c839b1f123df42d1845d0ff21d7c07d889e8b4f0e741cd84a51f0e3df41f68f7e8b33126c4d2451d865e480a276c37706f6241a236c7170cc21fcc3fa88510f9e1ccc396834106ee249c49d892f088e11b424844eb8af647d226ec37b2069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219481187a310a23a4443f469d8952481234bc57d0095075606190de839f063c0c5836f0491072e0c6818b03aa072c0e746918eee011c27e41c58b0a023c7eb40fd833a0ada02cc18b004e081c0448a610389003e07e8059001d17b62f6884086271b8c15683128d1f0a5c7f4468d802a00440a146858b1e0ddc1978f4e8cbf3adc0a28de288c70d7c23142178662085a0e5c28103950b2638c82c885ab14cc16a422f800208ba183c587060d07661ff81d88ca70c843c943c38b2e0f0a1d8c015076112b61f98cd8806b0af401a41ed86a607b21a7c34f0959193e32a912e8c9b000466f422186ca0882231c31d1c010f061b68462842f0dfc10b43bf877e0f02325c35123f918d61af87f083d70cc40f541ed86b607b2313c2010bdd109e213859e83c307843138289052a2192313c1e10c332314145886c83c307840c6818f05020dbc8f483830cfa09da0f0c61910c5072e0c6818b03aa072c0f08dc6844b0c7414e82248c3f163481f4619852a0a44451461786ee0dd446c461386fe0c62307c57d0741183635d86b70b6918260c8818b21ad181e18e85ff86c63f9c39145f3846e0cf43c845f18afa47422f5c57d0b3d17a629f830c8bcf15f47ef44bf894612fa2d7c3752079146e28d85af11b9073e6e781cf1ea50cfe425884f0f0a1d2c30f833f070d1796748838f108917660c6819110a5174e18e83348b9b0bf40b390448b970a743c845c5831a06441c0813f0dd20c622d8c377046f16243f040cf819e08dc79545af865224122d6c38311a9162642785678e960eba28dc321064a238212dc25b1b1636146cb80eb1c2514462888db11dbe054474b45118a22369c0a58eb48a23051c0a28de083cb09ec0f2827489d703e43b185a089a700a452244b384f6442c0f74497854a3c62246c59109420f2c24b44878956168a242c75f1e8d11ce142884488b31d8c07c44558a72167a1f7c58b06190f8625485a28787133c09b85288763008c00e801887430d8c774838a873f163c2bc87450fc10e761bb83ae847b1d2407d422f845e08f41ae439b8bee174c1f6862283a7170419882a50b8616dc0e9438d80de40520d6c2eb035a014a186c5790b3d0c1e1db80bb08f90b5625e858b0a250b261ac834f00020b743664019803245fa15dc019242d0ae600c8f64856f00648da428380324552139c0191fd509c600c916a84d300648c8425180321e3211ac0191cdd086600c8e6c842f006478e41ef803246020f6c019230907ae00c8e1a83cf006485a41e5803218d20efc0190ca5074e00c90fe8343006486140d780321b9a057c0191ed1024e00c8fc0811f006480440898032418a02ec0190b95009e00c802680ab01ac82c400989de3a72003c0070112002405740518afa163c2d740098012022430e8007011a3712004c00106b2001c1a7800905ba0a0404980550a621bfc0e98b5b16ba2d6422d8b448013001c02a8001069e0d6471780090dfe0b7a004c00701120154028809301ae1bfc0478281210e1a7c0b386890dea017400481e71a4608d4693400980023394004805281af0d541ac804909de0f142db9025003a040480586f50625024e04490870126023434f8af08127077c03485730ada159c2b8809280a315cc2b685670ae2014403482c921b2405a028c05104d2001c0448055210e099c37a805d0dfe023c30e80010d3e2bc431181eb042e451c45940958afe3c6a028c01900aa1bfc37a800701121874000871b0e320d541ac81a120b601440ef809506263cec06b41df800e0a0c04441a18112187400385710ace15b42b9835b06aa09ec0368dc50127436485e901680bb17d42f98d8280ab00640f7805d03ca077c0c680890c3a001c38d87190ada15c40d0808f0e22185c3ab921d0b96149c0f585e50bee024c0f68cd11a5e34b402a90892175024e2fb861d0002014434486870c463714406800b0f72079c04941a18032063438d87190ada15c42f486ed1c2a416c29281a103d700040f58d22834300040f68ce31a6634bc0f181e90a0e343462d8bf10342123c65041ed8002079c0f681f119de086466f8c5317e206842478c988433000428185070a1233cc1868cca83df022400381ee80bb0224003805d03df000467581e71a5101760f281df0112001c0f7805d0432079c69042198baa079c69185f703d2316c31185f7101e20347fe87b90f5e015465c90f119a1017600085730ada159c2b88ce319ca3fbc2fb805d00a607c462985d300020b24004c00918f10176000805d000207b467141efa10e077a0f2c0070112077c10c800103ca07bc10cd087247907be1fb8001210e07ae0f38ce683cb079c67541df8112001c05740b18e96476a057c001016202bc67140b18002079c0ed8cdc815f079c0e88cf68113022434d8089011a1c2400380af0dfa159c2b880b10bc213dc0ef8d151a3a079462c8d0f09ae10145ab41df800207ac62d81df18a502c600081ef031a086405881eb18a508660c691f283df006438c871b0c4a172a0f5c00103c207ac67141e58002343466f82b91a39074e00081d319c633c415d8cb283a70adc15c82bd197102c60ef81cb19ed02be000834f06b21bf416f4089800233b40038d2b011a0794635400781121c2c00380af01621a7c68b40b180020784676408981120234058409580d20d6c1aa8ca88113) (ReplayFast.packedGroup 6 0x15f41c98399072a0e5c2cf8ea10ff21f14887891d0dcf0ecc38e4609824e04c407086090afa26bc0988897122e3f7447e89db06ee0ebc3d587cb0dce168a304c58b0c120e4c1ca859f0e261fe43e2871b221e21ac7ee88668e371c6c7ee890b220a242238dc71307260e641cb88e911ce0ecc38d8ea10e3b153469d471b8726153469e46098b16222448683810e2623c42c58399072a167c3f987ff0fbe1d2c86986cf0c1103862c58399072a15ec2cf87f30ffe1f7c3a590d30d9e03844998889121a1c4c1c088f10c1344a402d40e18af6167c3fb876f0852027c401871b0e26219c2bd8713013e200c2cf87ff0e961fcc3e788ed0c120384880471b813e200c2c2886f11c602a4452836f02e2043427444298af610a4437886b1fba219c389c35f06560d0e1cc8397084e0d041a18ea08e1f168c3fb87078ede13a2214c393072e15ec25484288b8b14b41ca83990b16144c3a387f70b3e15f42e289448dcf128c4ce45c58a5a162c1ca83990a261d1c3fb859f0afa0f8c4d7852d0b160e541cc85130e8e1fdc2cf857d10ae1f943a589db06ee39c41d789171fba23f2296c3e3135627544e685930b0a0e641ca86e3127e224447c837706c6145c19583af1bce244c3d1838110a21f7c78985130d9e049c4cb8377075e1e9c3b787a90f021d7c195807d052a13a4086875b013e05c41a5836f063222c40d785c48a2f164c1bd86d90262145c190829d0f310f8e37383e30a5a01f4448452d8dc624fc47c837706be045c19583d087c71b9c2c984d10a060e4c1ca85790e0e0f8c69d8d350a9e108c3878c5c87c71b9c38385790b26134428183950a5a153c6a683e30e1e319a296c6e70e0e15e42c983950a5a1c3e2cf839307320e543f987f50fbe1f6c289814509c114b62968d4d085e3182296c4150832319a1f1c06b07c614b2383c5790b261c5c1cc83971d4110a621484608dcf276c4ea858b0afe0e641ca86ab0dce0fbc48186cf0fe61f7c2898127026224641c0833100b51c0e49684a310dd1b9e1cc839521a63fdc1f746e38052224236ec449004d1afe0088e168d570e4c1cc87e10d7a415a342c07f07a118d6098863487730ee47a84619854a0bc230bc6b30e4a18fc31b4609872a0e5c24e84928a2f0e641ca86d90a2d17662858f348b8f26d44998295036d17160ca81f28a37165c76044e980fa0cb40b044e589ca154c27444d382ce3cbc09242bb831605fa116c80302460db4862822d05b90a0e529849b14b909de0148a6e84d3168c3b18f4881830ddc38b81fb06c20302021c20106960aac121868f0086007a12bc585007213fa128c2170aaa16ca11ac37903620a2c12b42198c6212dc22140958a7e1f8404a884d0ab21f2c2f4421786fa128c0f7c66f206907ae2bd82ce83cf0d8490241e189a62d620e2c3511fd9005e00b81c483a7005c0e941df802e0aea0e6c0170505072e00b82688343005c1284191802e08d20c7c0170431063600b82168317005c0f74181802e07aa06bc01703cd02be00b81de8127005c0d0408f802e035a045c017015d017600b80928073005c0474027802e017200fc027002f00e40c585c7031a060400b801f010a1c2c18140638c7e46ba01cc181031a062c23686830c2e06040c6818f0322018c13b831103c2171401c40638a36078401c83810b8900e60c0818d031611b437e87090c2e005c00f81cb1ee23bf47a98f7b011610c42128f7907ce3dac0e6803900c6425c84d451b830206340c5846d0dfa481c30b8017003e176428d86088c2f06040c6818b0de611b2304c0850395078630c828f03c1171e0f0828f052221b22e2c32f064e24120e6c181031a062c7808f57039a3db22dfc14902aa3b4a28ec14902a636b20e7c323070d06060c081cf0b8a147444d887f0b2a0a040db87a51faa1eac3e5829710c63c8443b8017003e223c2be845b0b4214c424c910910e618c404284430bd20ecc443451d8b8a073c0c082970502005c00f80850b8e16fc4e9851d0d2d16fe00b801f030202141c181cf050206340c78191036e0ddc2ca87a30f5621443e58f130e661a5c3678661005209fc0b985bf06320cca2e3c363115226844ca91570afa116c4b692050a62150c29f849912a6262c31890808b8b24f40e78181125621b4140818d031e1a5c25187f90ebe0e0c03e80f9018616b6344827e8457128c81f41cf93b2272c0c0894306ee0a0414b88b5119e1e8c4288895031a063c2c787330cc2073c13f80c313360cbc251915a839f060412685ac83030a6414081811296236444d89d90c2e44dc3d28fd50456260c2c08fdf07421acc31f81cf02ce05bc30489010fc226cc7eb89c313a612a4820418185320a040c7818b030221b44a1836f0456248c2c0893d09520b3c03e87f90ebe342c07d418185320a043558181139608ac4be857b0a3a0b3a0c0c2990c2e0604115c0bf0cb6073a0c0c281036e1e947ea87a310a20d8c3558299041e060411588cb12ee21842be920d0be21a141d085fb0d46175c3328ff320fd08ae00b801f010a0dbc14081b70f561f2c3d4875f0f4a3f540c8818b0b0246f41d086b30c7e073c04f816702de0b9416788f700fa1f842df80fb135208ac253854d12bd16fe0c6818b0d3636da115c5c70b7e005c00f819106660e042e2822b0ae2001c27d8631078e404a355c281112a)) (q (ReplayFast.packedGroup 6 0x30ba2d9c4a31859094625182508b13185c391452d89b6007a1cbc0af00850c8e0d8832305123d4a068ca6d01a2165452c40d181a229a2083c1070a590e4e1bb83611d220a147e740d194da0384535857d111629641c989ef146a0d8c1bb80d1140a0a5c3138a4f0836126c3f987f50ffe47d44288fd50e96198c3348f130be23b741c486a30bae42cc41b83230dbd03461bb866f0a2e40d47648a4f093e02fc32d8a43122203421c9c57d06d228d41bb8397149e0e4c8de92050c1e116c3598499093e18fc298858914850e5e2be83968b1318dc068452d80e2050a28bc49b0cde47d21cbcf210fc6106a1cac1a51cd61a421c9c28f14690bf608d82fc86831b2c756426d8dca1b84013421386ee16aa070c26d139a03844d5821311f209b437142138afe045c1a04205865617ca070c26d112209b449f839504da038401488f9042626ec29d89610b0a081449f8397132e27341d787a50f8e12dc1c9421384da1614102893f065627341b3871501c214c47eb84c71f661acc489829d0bfe0c3c1b98212872f09b44ea826d01c226ec29d8961132e00a447c8205139a16142988377075e18c43d287c707260bf41d988590996450c21c83d907c50e4e1368393072e25e42e2849d0c121182273c5931bcd0ee60228574840b059c136893f04da08141cac37713a90816136812311f20cac08689cd01c214c41028979077223441ca89bb098e3ecc4488913051a44dc3d2878f044a1acc756896100fe265c06684a121bd0e56136820512f2048c47c832b01c214c41c983950a7625841d991932442112422581a10072139c1ec8f971dc61bc42858fa889cf09b409188f9065604841c983950072064403983331f2d0ee613689d504da0384090811b03160e0c26d835b137614ec4b0812311f2145c489819102fe15ac8c9435b8b2e022c0bf420584da273409188f90772161432488b1075e1e943c7836f0c7e1a3c468845106560d9c08680e10a62224414684e71376131c2cb8fb312260a7415f819304920d6c1028203089d139e1d787a70ede0cac13680e113aa17648d443b984da27342c0812311f20c362c48edc84db0384186826d07710f8e05a80bb003d0ee629f89ae84db0c344ed830d01c213442988397112e25141bb85430a7225944df8e3504da23f41d787a30f5621443e787cb241a07ac4ce86cf12fe16cc38d8f7511ae030c26d83998b0a04f4045803907710c36186889d01c20c3429c853f0a6226d44e2894d098e3ecc48c8729061d0d0e234830e86830e4c1cc86bd0fc24154273430d861a03842988539127222342a1895b0c621d1c93343398c7e183a186c0e10a62150c29f858f0afa1c541cc8397061a16843f987f50ffe157c7ea874b06820ce439186b30686161426384fb02460f8c2c7857d0b421fcc428839707321c542af83410e621b3c19c87f51faa1c8c35986310e2210a67d9833287c7239c1d7891c868715f42c785a10ffe1d2c2e38888861b0c34136c499098e0d0c251849b10ea21e41368eac8687131c24c888112aa12a44b7871d04db0ecc2e686c30d8e3cf436e40e181c20f8c390826d0e890cee2c284c70e3d09b638b857d04da163c1c98399072a0e5c750859f0ff21f1419d886f221e24742a58d3b1a9a104c3818d5a867715f439f426d8afa163c13688f30e2624e2136c7170b1e0d0c4ba857d07320e5c750859f06721fd43ff8fd50e961c8c359826d134e200c04f8429061e24e2136c57d06da09b4086893906760c6c1918f0d121d0d0e2be839307320e541cb888d1d42167c19c87f90f8a443c4ad834311e644144d3826d021a24e47d0852d11550d0e1c983430dce269a3a2c0e10e8a26fa3a3c4a313211d161f187210b1e25143a2897f0af61c4c19d88fd06360c9430c89168e8b0ddc2c787170e8a26bc3a3810d024623f41d7832b0f461e9c3d588510ede1f2c906815d0b461b3c09388971eea12ac2a389648e8f161c1c98395233a25944ce849f0b461fe43e2910f112d1d161cc83970af217a41368ea10ffe043419c874b1f420e2c45b8293112d0c3618688888e7f163c197833a861b128c4c6426d87260e642bc826d06191c861f180e113761c84371832d11f11c8649f83770e4204342cb89cd06c60e243d187a50f4e21443ed876f0e7e26ac0ae81270a92421436787310b2a265a39fc393073215fc27047218e4226ac49f86e311f217cc4e64721927e131c2c2871706ee3f5c2a48e35139a1acc7d988f906c6244c1c485ff053a084e3d285570b8a0d1c3c78fd51f420b04390821311611c7e2a384fa8e3b25bc4c68ead12a90f8e1c9839713b627542be83e3130a2274254894d0b46455c3fa87ff117a1f1c3a5836f08be118489b863f013e1a3c46d43e381c227144ed871d1c6a240c2a484c713aa25347d98919063a0f8c2c689a28e3b26d438e86bd12062534151872b0e3e2272395c4cf026e0464893471f93aa1c7c394c7ab0f961a5c4d1471fa26e0c3c46d89190316315a38ec9b513aa15f41c9839909be1f7442489d50be2253238dc395072e1aae2c684928c13027c054817106de22c22e2c57d0b0225e2296c57d0e2a0e641cb82931d420d0481e43438afe1aaa19dc399072e167c1a187f306760ce42af43e38afa0d8c1a140e187c614b42e28131024e162c0708609126621bc49289450e2a) (ReplayFast.packedGroup 6 0xf86746836307c22c9457b858d064a109a1f0c363051a44dc81e87ab0b1a1f2c1f08c0e8b972e8c61485cb18691a768ae86e715be2dc434e8b608dcf0ddc2c7853f0bd20bb476487f50ffe17ec7ea874b0ee62b8c3738ada8ee70a3489b8fcd16811d861b192048dcf0d8c3918725061e1ae435a864111821802303c28d04a244dc7e68ba0859f0d7c1bb858f22ba1d841678973172e2c4c609831d0c0e0c346f386bb0d6e1b9a3b4d15d0ec20b3c5898251180d1d861af83770b1e0cac2b3c53f084d0b3e1bb82cf0ace1ffa3aec201052e09023adcbbf042e2bea3abcbb3042e2be23a9c4a309522efa3a8cb6d15c6145c5b2474f851a12a430f469d86c60a3434e47498fc21f8c167474780962dba3a2c4a520751d065338a2b1436172e19085ca8e7f0a244fb473d80de007a39ccb4715b218245a44737803a004409242318046040c1184613837a184a394c1bb0ea91c8608882208e3f14fc81e471d8172007a17ec4cb05f91c6e103874d00311c4e03e832d02bd1c0e2eb85f28dcf19ac33285f38be641fa0d5c2010d0e1a4c8b382430b6e06aa371c22109811b862be85a10fc63c8236fc08d1b6d1b7633988230aa91b1e2ca8de685371b04418829a8c6f1c64815462786de02fc7d0835d244e0922306c5b50bd5180636f87ed053517ce40c855481c301fc8ee400f81c2003a2f5c0e10c19059607081648b8f038493645c581c247922dac0e10e8115560708768898303843f5446181c242ca163c0e10b690a6e070879c84af038439b422181c21cf210ac0e10e7103561018190817b0e0c32d836b04020a5c16380d51b0e0d3c05e8093234e12ca0fec65b017e3c0a0f3c6152285058e06881e705362f74620802916ea0cac1b185f3186e30ac12b8acb0526455c19a8c170f461e943d488510ebe310c6ed83771bce1cc433086630cd2058c24c84a117fa07f431f8911013e01f43ad41fd9faa0e0c82682210d6607e4881854d0236048431b86950965058e0148b7506560d8c38a89b902c6155c0fe864700fa038414983350f521d7c3d190df0eb6031c06580a5042a1404352829f1e2d07f6070802916ea0cac14983350f4a3f543c19157182e17cc61b8363137241340fe82210d6e1aec3f5846100f201fc5fe84918766153410c446181c20d141958293066a1ea43af87a50f1e437c3ad80cb014a084439e810f057d058e070802916ea0cac14983350f4a3f548ab8c170be630dc1b1871513720c347b3863f0c8e1acc35b879d0fd61fb436f829d02c601fc5fe84b70a9a18da0b1c0e105260cd43d4875f0f46437c3ad80c70196029410a873d02c6140212bcc2b00522dd419585f3186e0e0c1b1836f052e08042ac8f95182e310c2c0849d088e376c1bb830d1bce0ebc31f86610f4a3fa425987c71faa027c059801d099611848e883a30d66095a14dc1e718822f7459680d118560d8c1ba802916ea0cac14683850f4621447488c4284433f5438a8edd209a155c11041e78aaa15f4068829b03ce126425184a9095612446048bf10ab22af41498c2f0b1e0ddc0db91bd0c1e1eac359863f0f9613022acc2970c4d124606884ab0952128c24c857d09220a4c58f8c0917e20dd489b8fdf0c1e1eac359863f0f961714260c5eb0bd214c431b8c22892312ac25484a3093215f455e8b1f18122fc489b865b017e3e843d287ab12220bac08687db0f96308c1d1853f0bd2156427041e781a215f4248829322ae079c26085c718361fd43ff8fd50e9617c418783350d662eac19586c316f1130614983630afa1302248c0d10c020a5424846918556062a2e3c04b0b8d12461b1857d240a1a440ff8c2f09222de2348d205159d18061b180d10afa0a54260d205166230bc1ba861e89231a5c195920285370a6c2aa42f581c21a8c35c879d0fd61fb439e86df0982209214dc0d1179a1a4417a8aa50d2e1fe43af87f51faa1e3c3f987cf10a208041b783830946163449b857d052e189c5e1844703fe2d341b387250e4618fc32086451fd2090c1a7809f03260d7414d8491054e2f82248c0e10d6e0d9c3f580e100fa0cb407a82bf018e032c089810f0e790a9e334872d0c0212420ffc29704020dbc1c182c71b0e07fc049827b096604648d382a70ae2370a17acbe101c215f41b486970fea3f5439286430c7e1c8c3fb876f0ff21e043af91a517860934251893705220bd45a687e117aa01f419681951e9203e40f981f7013e028405280cb0bf224443068bb70efa1d042a191f7025206e217ac2910afa0da434b87f51faa1c8c39286470c861fdc3b787f90f021fcc42891a51786038403e82b30d66128c2c689370d862e1c1bd84dd0e6219a4369879d10621b0429f8269064e057c10e82f503e51b0e151836d054a0cc4786874d0762072c0c584da8d2303445808bcd04a22f8230bc0bf238d15560688bdf0aaa31122d9c29303cd155630b8b2f0b660e0c1bb8555159a0a5c1008627183215ec0f591f50ffe19843a58ff104f60ebc03680d916ee072c0ff8271056e15c42bbcdc30315155661683770b1e0a4c46781e70f461ea43d585550aee15e42bd87cf0ebe1f2c61c8c190b4614c42a18bff096e18c41d991430872110c1e483d900f2124c07d80c3013e136c01c911a8c2f09446164609895e1f4c74845d98522488a2e6c32722c9171e2d085c58b1e))) (q (q (ReplayFast.packedGroup 6 0xae168801d06de00ac0c7854b05b60b4a1aac36f1d560efa16dc72d09720dbc314870d1dee1442169c597039b05fc1a886ff0e1a0b820c7c36f005605c42b1801d00aa0b442cb85270a52063c0e642298d6214820c7c06f0dca18a4379807506020d5c1e7818f09e107362cb836f02e2158c294817f06a201d637686f705c100ae00e872b005601d40bc811f0e121bfc0e6870d0112460c032806d0452097203ac59705a205fc1a98c5700aa00ac2a5873b0a620074395811f057645741b787090dfe1c340c784630e5a0234123828105b601d421d82d307c22ef2169c7570e5a168c3ff874b08b6181c587407580ea0b4a16dc02b0a960074168859702fe0d4c1b7818f0e1a1c2462b872b023e0aec0e082d3811a1cb403e8de11b92076c6fd402b8b2e0b4400e8675005605e4169806f057314ac29386e50ae21bdc0e6835723620ae20e6c36f03990b4e00e872b023e00ac0bc836f011207368cc816b800246fa015c01d023e0b442cb817f06a60dbc39582bb09c6147c0e68055078e0dc41aa8c5702d6466416d82d323ce00ac2ba818f0f62023403b825b0a4646da0c7c69f0d26091a015d15d0b2e15bc11385270d9e063c1eb84b90a4211145e49215005514862c7850d0e91147e04e8227089a09b2271c3532329118e0bf92072086118a168c23702e60074395836f05a2165c2b2851f0a421a7411b8175027a0074395836f023e02241ae82cb233110ee27181d908763e8a358c3770c7115961b7801d046e1cac0ba8173059b0b34168c1710aca0b440ce86288c730df47b14629a3320d5c8c7803685a304f4045808901390b3633a872b027a08dc09f836f023e072c044809d0ae61134168835d05960b34124818f21821c442e58774846f02cc35840559c6a007602a8639003a3e843e485590efa315c3148e8d0f5608dc3e5858d0d2e17a461f473d826e1e7416746398ea20072317c4ab09462fda314ce8d075e1dcc57245a78ac6133c2d34601a04a00f421f45cb8c5218bc0134463811a096a04dc4a30952303a00ec09b0a961cb425c80550a921f242cb870d0c02118c0b380b90a2242f400e80650576315c1f044638a92180437a870d0a961cb425c836f089e0f8462b90a505e21df403683570a220f3c8cc444f8b2e0e0c14b817f0f2608ea222c597003e0aec1f08c5700de435215dc3830575071e192832b1685026e02a809b0f921f4c30081c702de02cc05c84450dd2315c86a83c30e7911162cb83e107060a5c0bf834f0186062c22784cf078618e440485270d9e1bcc3508ff1088a0f2424c81af08c614fc2d187f30f9e1aac2e58b6e88c72dcc2318ba6838f0dbc34783e118ae3ecc3be81c68c0304fc09e817502e60f8410086008fa7165c34a8693031e19f41e187d30a5214ac2b184cd015e0f6c38e836f02e20494023803d0eba1df412d47d3827e05d40b9900707c11f265a98bdb17ce1ed608b809481371614263859706de1ed43de8f750a361bb427d84f702ce1a3c04d817f06a616a48cc47bd9f2a1614263836f026e04f40458089016646643dbc5a91c5a13da3dacf950b2e0dbc0c79085078604f4045808901663b0c8cc47b187ae10e4379852a8f3f133c81287698cb646e202ac79f00aa3e843b487990ab21df639b8dff0ef91e662cb85ef82fe0d4c05f836f0cb646642f785a90f311e7e3b480551f4204dc092879da04a1e6e02380bf0cb6185c3ccc69f05d51da602a87518a92165c2c384c70c9e02fc7ca8fa102360b3c3a7cf750a36185438c464f8c72193a38cc4c7034209b41dd921e859f04f40b9808b0112441a02ac71900aa15ec2be82cf0b1e30345b28bc709460d7c195837707121e8c3d588510f961cc42d186cf0a623dd2396c4ab094612a45f4405580aa1c6609b813f059e3e5409e808902ea0dbc0b9808b016602742b9835d0d52165c80c8585098e152429284f70de338a42e0c3330e2101562cb805502fe0e0c1b882cf098e163c2a485290d9e1cc442d88510f9607ac025874f0eb50156167859700aa026c1acc5490a35026e2c284c706de01bc06e809b0aea1c64000800720d60f5405740559f2a1614263859706de036c06c818b0072042c1ac8575089e17042a480170a3614a427c80450d661b3c378805508261cb43a985108e5b483442a885b1faa1f2c8e881eb00963032167d15d059d1ac605c808a8d3b15c491b800689a713343588528859f083c28182cf07060804269813f027a05cc300c297164d134e281820f059e0e0c3a487f310a2165c0bf872d002a02e414b823b84020dbc2698fe9048205c4117856304761ba4356423b8a5e08ec29442cf8e921ffc3a587f51faa1fcc428858f0d3a1da41bb920d059e1d4439985fb05d20d8c39285f1226e175c31986a3117e1802396c1790b1e062c14b82010f261b3c37486e510161cb23c9c4cf0b2e0f0c297823b8a9608ea3a4c58f00961d2211dd08704763fc2227c59701b2113c0c547918e6e1df680681248d3b1b9c39c82510efa2f2a167c2cf0d39113e267844e8f1b0a547e64785984e0944594471d81661c723bec7e117a11dee2bd8c20846f30a45b7823718691d3e3d187f3075e07ac5af474983d617a460346e7a2ba2c1456c8aff0e922bea1f0ce8d22ba1b9c1b183e10a7e2cac60a874f18511b9e61a8bb1166e012c192828d2405) (ReplayFast.packedGroup 6 0x4534520819f14ca294c52383a5094a3eaa11fd14d0a62067c5328a53148e28a41d284a5064a1c347cc419fa132067c3ff42378b1e02540158e35003a28cc5168a2f0e8a1fcc428823684770cc430c423794623a440ff89fa812b0074015914d012a08dc51d8a5514e6131c2a58fb314be28ac2c6830f08d2106a11bc0951c6a131c2a5801d00563ecc04b86cf0f7a3dd2119ca2f146218e44fd849b03dd025e8a6809706ee483442e874b05960c3c1d78a0c812f163c5178a1d14620dec286841a812b007404a8097023d089e526849b14ad047e29f8a66812f165c00e8095047e473c2a5836f06ee047c04b86e918ae0e047d9813f0786158c86a806f0e3a169c0b88c7f008e080411d824905020ce204bc11f003a02548e7823f0a9608cc04b8631044e1e947ea85f10d661702113d26709320f0c1bb858f0b2e0d8c00e802b229a0dbc0db838905020c6c38886b30d52474442188510e66198435086590d9a170c2698237027a05d4117875d201611b204bc11f003a02548e783770b1e08fc015914d0d9e1cc442a885b10ba3f543e5874b1dba16840db863f09320a0437986a1069e1b942a58097061605d411340978d420d3c2cb836f02fe0d4c1238243012e0c0429184388467047c2a5826d023e007404a91cf06ee163c11f802b229a1b3c372873110aa216c42e8fd50f961d2c76e85a1036e18fc24c82810de61a841a7859706de05e411383570d5a091c2678096844f0dbc1ae91b3040219e208fc01d012a08fc8e7811f0466089a08fc01d012a08fc8e7811f04670ddc2c786cf04661cc211fc53f14c908ce42e819f8e960ddc1b185aa812b0074015914d047e315c119823f18ae152c00e802b229a0dbc2c7819f0b3e1b3c3fa87ff1faa1d2c1138095046e0ae41bb82cb036e0d8c76e8281071218fc7f483290e7d0b2e1d78a18857328cc51c87e1141d02561e1859706de05fc29580950a520d4c1eb871d0b4e05c40239198844f152c11381750a96089c11b83c306de0b32113c3c30b2e0dbc0bf852b044e02541a983d70e3a05c404e81ca847f152c1b7823f05721ba47d9813f0786158c86a806f0e3a05c4227877c8573007411f80770a9600ac8a6819f0d9e09b61e1859706de05e40b9852b012a14a40378571099a1c74158817106ba08043be423f803a00ac8a6811f0d9e1ba40cf8233947629cc515836306e60c9421382298b1a297a08fc72b0a960dbc0bc81730a560254037871d023e05c20cfc76505da0dec50e40958ac6387203bca671436045c5398a67012a286a015c02b1f4202fc2cb8077033e3e5408d82cf0bdd067e05f802b00ee3e8439e879880ef01dc01585971f4202fc2c382fb05460464167817f06a6441c0e583db07ae19d427183c5004e19548dc864e80ef3e8405f826d04523e8403b802b18ae067c05f801d039a2904119873d047d09b6015807718ae3e8405f801d0a6215240e68233047e040416780090f3508fe2cb817f06e21d94367879f0a5d08ce3a08a72833f3e8405f854b04523e8462b85970a963aa470480bf06de1e6408082cf02ea067a03bc02b18ae165c7d080bf0b0e0dbc17d82a302320b3c15d817f06a6138c8838077039508a67ca811b059e146a0e6c57d0af22992015c1cd00de3e840b9802b04521564808877d0dca367a114cfa1017e156432d89110ef907367d08173005602fc1b78597039a011c11483590b4e1bd429742298b2e146c2d38526839b3e840b9802b017e0dbc1ac877d06b2165c10082490f3e197432a826d0a5d070e2258038833f46cc2e58600805705e40158fa1023208ca015c59702e605e40cf8fa102320a8c2cb817305760dbc015865b20d500ae00e82fb02f205cc0158a4100ca01b430b869b1b6e1c347a0402b8cea165c7d080bf0a960ae200ec597005602fc00e872b05460b3c17d8fa10b0e19d40e6817f06a6138c88381cb03860f5c1ed83c520c219542248482838700ac7d0801d017e07342cb872b05460b3c0bf8353220e072c1b782bb09c6315c17d858700ef08a40e1854b0a56149c8f3826d0ade01dc32a84810856120a0e1c08d0b7201dc0e187690a5d073600e802b0e5605e40e6823385463e8405f836f00de02240b582298cb609220e6c01d0e5600ac15181790b2e02fc16781cd033f0bec7d080bf06de067c165822f236609b4295852f0a9646ea0e6c01d0e5600ac15181790cea165c05f82cf1f420ae42a58007003a00ac0bc867506de08a437786fb05be1ba40e64229800e165c01580bf003a1cac15182cf1f42161c297856f04521a7c30b422988fa11dc24041cd86ae196c3134075852a0a2c583405597a60334583402b803a1cac01580b30172007c2cb82d10576059c04f805506de01d4298854b0c7612e439681cd018601bc0328f3f0e1210ec89f407580aa0074168802b0e5602cc05c801f22ba165c15d809f00ea030c037852b21aa1b3c114809b088a2f6c583828b0b9d01d602a836f003a0b4401581670e5602cc05c801f0b2e05fc1a882db033e08cc11f82e507ae01d429542e58b2e0aec62b91e702fe0dc41a9915d0cea007c396808d00ee0f6c83082e5045240d43678661044e18f2172c08d0b2e0aec8f38445171a2c1c5de807f23f50b6e172870105b90b4e22c85a2831f163461a411f823e0dbc03783d50112361c0b580af0491)) (q (ReplayFast.packedGroup 6 0x19242ad8e6680c7018c0b782b116362c6416883770b1e16843ff874b075e0c3c56d823b15d50ac61588c0f181a0a2410542b18b1a007415885a10afa2ae41c98c2085631fcc3ff88510e963a440f78aba82df018c00e816f056229ec5928b230b1e1b82158c57b0b1a106c3ff874b05620d8c370830f150229dc1bb90b7075e0e241c0813f0d9e130c53a42b1966e0f5c1bb83af04762b8a0b7c57b02de0ac41dc85a10b1e085c52f42b1986a0ac456043d794fe2bd41eac36123b50ee63fa87ff1faa1d2c790913713d50e2e14286490c1d0d0e144910086730e4c12889e882df0dd42bd858d0a2e106c3ff874b075e07bc4fa8a91051a08ec0b741ef86ea07ba158c361050a48120f7c285119d018e0f7801d00c628c20f7d16d056207bc57d42b1803a163403bc077047f28e437089e483df2f241be81ee84670d8423940d381a63a42105c57d0ec1011e00e80470562082c023c04704661d4c25184a9003a2ad4149823f119e1eac3e587a310a21cb42a5809b181a48342be86cf0e9205cc7ba426d977e02a45504233803a08cc03bc4e300c6094403b406397a2018c57e4233803a094c00e84cd0f561f2c1a182170d2e1dec025407780ee2c120d0d20f160d05be7e68a9a80ef2bf453c826d15f5018e5df8f311541011e02380630972152c34c8499003a01dc8a691a30466499c0b7404780c612e42a5869909320074023833909c645b42c7875b03420a1c3708b0483432a841288a78808f007403184b90a961a6434986870d3e12641c584e30c72011c8b692110d9e165c263854b048e149420983d50341011e1f3849922ba011c81a8e7f1f1a3e3c85d880d0f72406c7c08e65083e3d6c0ee8dd687173a34269847d1c6a1eac023914486873a3423e84d30f5638d43e5915d0e91018e00e806306860ac6141824905560f5c15891730936280414289ea8563183c0db82b10f46126c4288e9113fd0d0e031820b803a094c03b416f93e60a145044077803a082c0b780768563292c32489ea855728bc24d8a3082df131c2ae816f14be27d452a8a7304db16343704077a29a007403b82b104da44b481f92050451082e2a48531229a00742d187ff0e9601dc158826d225a0e2a03bc07702df4534231823280c70074267816f09461d4c396809b095208fc318858f16222ad45ca8c0d051a0d84192860f00c6379a0b7c4cf0b2e00740b7854b0c62082c12982aa86730a341498a8124ce29fa155cf85008e131c2c2834306720212105c54b003a096c6cc816704a61b6a0b7c4cf0b2e0234003801d04b605bc0b681670556094c1058eb08557131c2a483b88417375412d81531f0a1c3438482ab1cca47220d0c58509ee13e40d08039089a082a269ce8d09a5138e5f38b0715563cc45e444d388fa1e8c3d588510f96134c2be857b05a230847488c0c89a7118c0258217986a2b0c8ab8c0e808f45740238216899f007414c42aba2ba18ec21d82ab15663a3481f92050b1a2fda266ce8d08fb233c1c5836315822b541288a7e808f3a3429f8046842f476429f821688ef1bdc7ec4469842a203a231d07b24090ab610082ac88bf366c593444f8a8e42121ebc37b07ad11163378a1287c3152c8f343db907243dc182852a873f0e7c02943d786fa27e21dfce7f01ce375a1cfcef5073d0e9672e8e8103a239ca1cfcf5903a23e1a1cbd03123ed0ab60dd835d055a06f41cb43718ac2423a072ce851ede03946f043558b461d8c07a4087898e0d0c19c80868687010401e84f88673019c0358ec083930724293430b982a2d9c3da8c208047008c00a8dff06b50b6e1ae82db0d5a14a2178ceb31ee2051c76c42e59d7237e40a28ee4828306ec0a090a485b715c4357835c813b007c38e809c85a315f42bd8b18859b111c2bd87fb059a117a03ac07522b10b3e20784031bd90b3604f863f0d1d085e57f821717b50ae625184ab1765085e10b8bca856328ec11d823285572be45de8217176509b61b9837513f1092652a849b14bd091e263852500e6421211fc37306ea2bb211bc58d088e126c2494175898e15247d940979422127c50940958a921d3a036c5490dca1c62023c047187e30a41b1861e808f499c3c24045818a031c57e402b8562170c858401d8056007404a8237008a28ec5398a551492286c1b184a500ee131c2a485430656168c3ff874b108e3ecc5154045846e0254003802b003a0dbc2cb8047098e16147ca85491f6615d404b80450d9e046c7ba8525027a05d4044901106ba170c1584047847e0ddc2c78237012a0074015804714ca294c52387450ffe1d2c1654047847e08dc04a801d005645341b7836300da091c3748c571f6604fc86a83c31482158c037845b00a21c74140863f0b4e09140238170848f0074015914d046e08fc04a8a4121320d0c124406d86c60ddc2c7836f0a624264176845b00a2109c3ff86cf050218fc18d874b061e092462b813f05e20c54036835705561c741234249944a0e7c506423f803a08dc2c7802b229a28bc04a8a2d094a16843fa8fd50572131c2a485851472283c1b387230d6613ec392863f06de3ecc0b3868f046508de04a801d005638d411b8a3b14e629545338a490a7a12942d187ff0e9608ec1878a2a846f02540158e3506aa007411b823f0972092211fc237003a00ac04a8e3504760d5425c823e8493) (q (ReplayFast.packedGroup 6 0x7ac3f988510fea3f543e78139088e0a9c0f587f51faa1fdc3b787f90ebe12a429c857b11422aa41b380510e4619042f5807d065a13a40af8113021e04bc2da80a3018e03d203bc4a900ed027654187fd16a10226022804702c63d142bd85390b3e1fd47ea84de808b011c7a2804702c614e405981eb0fe621447388045011207fc0694089808a0dbc19882a523c246c41c091b3011e02b409d81350112234c2b98173013901160238163016607ac3f988511ce21fd47ea87c709520dbc29c857b008a2e2c59c847306ce2e1402887230b0a18fc35980d304020a5c1c1868f17060d3c166835d0746274483340d395ce034c5c1404586de0e040228201052e02be02186370cb202bc0499170808b011c2bd8163016607ac3fb876f0fe621443fc875f0fea3f543e784a906de14e40a08ad90dce230c582858506ce2bf40288723088e0a9c32085eb00fa0cb4274815f021a043c089812f02e216d404f804501e90506023816301661ce40238163016614e42bd80d309520df4764814117a102ce29c8a390166283c0ff89fb01a628c2059c57b0a72194c1b38a1d055628c406989fb0086166c31f904680870a5c100838106de1a3c1a780b3055a0d7413a80db008506761c08331054a46c41b591b3011e016c09a813b024e409c03e815b021a3c3416e86cb0592067402c88d282df04c40b742118fe61fd44288fd51ce2278c7908a2883471b6428a41418b3e1fd47ea83670e46166c3fb876f0ff21e0403e828b09d20cb427582bd04aa07ca069c57b0936034a09ccbd11e422a8204dc6370125011e04d801d042e11f4023813922ba05040d18a551576303c60a82930b1a1c7a0d1c1a3064a288454a8b9503a7128c2d941a38b1e068a09cc09b042e011c09c814186ee0dcc5ce41398136085c0238e350282007423e83890f561f2c09c8c2114aa1a5c6074139842e026c71a8141003a11f41c487ab0f961ea43af87a51faa1e3c3d188510e2e483436782270d6617c45cd8a5315722d94606829d044a0a4c251804b0582168c2ab8153068e084407d404782ea026c10b801d008e04e4136915d0616163c1bb832f03470e2421387ab0a7e1f2c3a48a4c82830cac10941398dd20dfc1b6833103a60a9433a837902823aec0138139031a470c0d1801f05be0c9e103816a862f25ec13f42f58afa16ca136c36106be2a1a10bc2ab0136011c10b8b8117920dec2c7916d178e007454f8a2f0b4248443fa87f70d9e3f543b78f670d66089c5e0853f04da0bce061828380fa0a44169426d870608fe8ea8237824e05ba113c597098e161471a85491fae149427b81210de1085e00e8a9f145e315c09f86e905562efc061858d00fa0a4416984eb0a623dd48ec4213864a2cea0b7c07d064e057a058c4a31819026e058809b02de02c4261836104260d84254849b14460c9442387a51faa3c8414142138af60ddc2c784a9093604fc252823b0dd2152c5098f750656159c11340b1842605bc00e8047046e08fc10b83610161085e11f8047003a05bc109823715aa0d8c058c0b1042d08fe109816f0af616cc109816f008e007411b81eb0ffe1d2c2bd801d047e0d8c3c68a98847f0a5490242378af6093462b80c3047e085c2c6804b0fe61fd43fc87cf1faa1d7c24a82370bfa09b4149913084db2b5445d8edd23a2191432086711042118435b823b152108fe2bd823b052a118a109c16f003a44b42bd84b30b1e16843ff874b042505be155804706b209b40b7857b0b1e168411f87f901521d7c7a4426d803a2aa45498aab003a27942bd858f0b421fcc3fa87f90fee1f3c3ca8fd50ebe1f143b784dd06f6198490886cf07b62a8c19388a100fa14fc36986d70d9e1f6c2cb83830af6140c0af8161024e04a409682f3047204540bf826d014616d4061866305ea0e2c3e18237074e0c5a1edc5970706131c2a4855d154214947ba82471506111c1e4812706420d9c14e849305ee1c8c06181af0d6609fc103801682df2f9c51d80a902dd0d661ac858d0b1e2f4a1accc57018604fc00e857b0b4208fc3f987f90f9e1d7c11d90cb15422aa454184470d561ed41e48359154502c62c683db099e02c43ff44df9c7e28e2269c37f20b9133e5d886e1153506fe0df8278899b2f443da8bca86f30cc4710425986f206c412c428389520a0a150c2f5054216d2261c4a9093600744f5416f8af605ba25dc543180912ce53989f504521b82252c4a5093612a451f41c983921492088c11102b511f61b0836315710276044809c883715ec28b43db8af6106a1d4c05f07510b661ed91e682d70b640b543ef8a660fba116c357045911ce29a84ec889b00740b141d386fe074a19fc361067d008629980208753180c2e342d1870612ca030c3f300c1018e1ba83771415011e16883a9008e018c3968a4a87530b4403180470e5a127c51e42498afa092219cc53f0af20ee2124c363084d011e168854b0752018c1248b11181a292c2be91370f561f2c6078749098e3ecc0234249803a0ce204dc09b04910ce625189ff06720922209c53f0bc50f5e1ba837716350b46031849b09520ea400e8a0114ba0b444f543b986560d7c21343a980c60aae3a982aa874f049c26f84e50976051429783c9082108fe00e823e87170ea41d386e285a30dd41c5423f847e28ba158cb8b1e422a4a0b7c6e11e42) (ReplayFast.packedGroup 6 0x29d42d984a315b90a162be823b02c6027409c419ba27a120a0c2c11f008e11442be8375030a0a1450d819b13c2113429c84451d91066e1ba819a850b0dd41b1857d0476058c2c581390a721fcc3fa903d10a23f5414285f10d66034c4fa8e9113d506161ba804708a215f414691370bce183c3d187a50f5621443c187cb027206140b1823b055507be09391f6823f0cbc08f419b83de0a143d187a50f56179c30788510f061f2c0c2411f808e1144746811f055a0d8c2be8fb707121e8c3d287ab10a21e0c7ea87cb0be204e40b1819b0b1e061484c85e90a862bbc1a08ae8833728ac0258ba2823f047c1b983630afa0c941878fb70bfe1e8c3d5863f0bae21443e58139089a0ac42c7819b1bce48342f485a10a8619842fd86330d46126412c86c10c6220ac46482568563282c0258b24823f047c156425985321a8208fc3730afa011c192830f08a23edc2ff87a30f4a1eac42887830f9604e42268185023e27d40258ac2830f150c243411f8afa0c3c3d587cb0272058c1b983251c6a061c08f82290491061e2be830f0f561f2c09c81631c6a11343d1878b064a0dcc7db863f009630a429f85a3093218bc14c86310d42198412c41858bae0d8c2be858f1d221ccc90690990b4217a433586650d46150c360882b105e095c40c87d9030e06140c1907f09623ccc14280e3043d0ab62be82ad141a2b5c89b87ab0f96012c59e42ad864a0dcc1b1857d1f6e211c2ff87a30f5621443e5857d0272113415689f700962b72156c373055a2a447488a88855b175c2be86430556163c1c98733241a17a433586a30d8220ac475825685571d1c50d42a9853a0d943d282a90f1e37f2154c7150f461e942808fd50e5d0a9e331866908c10a2e0418dba84db014c79281ac844b0894113c227059e07aa113c3fd0812102c6f842259cee37e210bd1530a3a3a4c0a68da284271dfc5dc41b183622c82108c325042107961ab82a903c908461bb87ac839f0a540e741a383460f72060c285063a0a7406041eb9f5a3ef42028dfa83470e34308908704f1067e03e828b05a5056e1499202816314e42c7837b0db205ac2a98764808f0094023815b0afa3082023c047004a056c2be8c190a7245742a98551178e02c45b28fdd173605ae7388131034502c60238025183214e41ce87ab0f96168c0588a5282b70094023815b033e306c610813906c61fd43ff8fd50e9617c48ed86b3173a0e040f5836d06620a940698f0d0b7a0b7c55d816b03de1c6c58d41eb804a30841b191db173a2d9c19583af066a0f5c52a80af05262aea0cfc15b004a011c0b1853902721ffc3a5819f222e294a0adc025179207ac1b68025008e058c29c81390fe61fd43fb88511faa1dbc7388921178e2e04152833107023f745e08a2f033a2a7c1b48f6700a21acc2eb86b50c863c3416f810d02d616f402d871b15f5016e29c84bd02721fd43ed84e10fee1dbc3f987df10a2486474886cf0daa016c26081270f820b54801815a83d700940238163168e04e43f988511ce22e0409c87f310a2084454f8bc7065a14e41b380510c8604e43fa8fd50e4628bc49087f310a239c43fb876f0ff21e040f5824d032a0a4403e871303e607dc09785f924d217aa0f5c1390fe621440f54211815e07ae57d8e91177d071e195835f0709060635e8e0a815f0a5c1c0836f040202ba069c36b07020cc41528f0d0b7a0b7c8d991b102d6023c069414183de2a6209cc58b08a904d61ba83ae81ab027c11c40b3821a048408d815d024e0aea02cc70d0e163d02022c1c701660cd442382931535010e10384d2804b0114012804702c612a404e8ef8804b0164022857b008e009402180d10b1614e42cf87ff0e9627d41ea8a2a81670d841af8a90808715ec02181ff02c6282c2c585390b3e02263ff874b0685010e04481c70af603442c58539084e0d7c50d402580b201142bd8047008603442c585390b3e1ffc3a589f5065e0092021c57b01a2162c29c859f0ffe1d2c021834303fe282a021c0d10af6162c29c859f0fea3f540598a1b06be29cc0218724816703442bd858b0a72167c3ff874b1436018c1d7408986e628aa03bc36b040213547f04059808a02cc04480450af601dc06a8539213208442bd853921321ffc3a5837702720a941b6857b0a720bb43678331070202b48138135027605044ef8ebb031a0b7c78685bd00b205aa0a0c41b13d504e614788ce81ab011c06840d381aa02b203bc089008a0ddc2c7857b008e034429c82ed0db2034c03b8a2881a7034429c857b21321ffc3a5834301a6060450440d38af6067a044c045011202ce0f5809da23a1ffa021c63f00850226022857b008e034429c90990ffe1d2c1bb858f059601de1b1832f084d01d61af828f032a1c9c1a282be808b15ec02381630a723d140228a3b095216743fb876f17ce1ff4555807502de06745c640759e8a14e42548be70ffa2aac1b7857b0b3a1fdc3b787f51faa2d4c239836717b61c9439185850c7e1acc03a8201052e0d3c0218b8d02620c848fb815d07062ef4086835d0a9a2ea203acf450af614e4254859d0ff21d7c02a8074808b02741b6804702c602240f587f310a239c43fa8fd5008a3d141588381054a0cc403b8ebb0e9a06342de82e105be0c9c00c409d808e058c04480451e8a07ac3fc875f095214e404e90cb0952))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c2cb854906820424003818b055620ca001c0470566007405e838306da08ec1518163059a001434f869b0d121a5401b870d0e0214e4001808d010a33a43d9880500d605fc13f84391e060d5c64f40038e1a0acc00e82cd054608ec1c18119000e016400180d901b60984138405987ba433c2db81a91e81000e159801d09b60b3408c86f70e021c3411d81630546000c3bb805903be01c406780b103d23f0c7dc850f1dcd02c67038db30a1e37d2001c2eb242602c40b3807d1c0638140018da882331c3422184410eee433c02c4037800a1a54344869f0566007416682a3047602f41c1824f006e33a43d9817f04fe0b6478140378566007415180bd049e001434a86890d361a7c166823b0706046401b815d0e2208dc0d483c5218e0b8a0aec4db0546161c1b686c90d8a200427a81a90b4a0ab4013403789b6110422190cf0eee0ed413f80372306072c36283d903d90466151824f09b60b3411d836d0dfe153c1d88019023210f41b891a1057504661c18777076a460c13f8d8701561882002c36d0566007405e80050c56189438586830dfa192c8bd400585660074166823b02c60a8c0f2831b0e1a1c0437b81bf023214e4159801d059a08ec0b180bd02ba001c0d1823f056202c490987770106001211fc2a306da02f416482730cae1a820aec4410886433c3bb8dcc82330acc00e823b02c614e4159801d047612dc0d18499059a058c2c3836d0b461fdc3b781190162484c23a815c8163287c0588a4882bb05c4086815c82330a8c2c382b3023211d403e81612426380c7028003800637ba0dfc383011a33a40428805096e05fc0df806904f215a411f917d01250ac66ef83bf1b3104661b681711b1a04640c541e585660074166823b02c60a8c05e824f05620adc16782cd04ba433c151824f04760db41c182cb088210f40b386ff0eee0ed416082df03ca3c0a15bc4b70a9e14e415b42b1854602f4127858704760e0c0468ce922de0ac425b817f06ae09e42b583c10cfa120216cc35707810b562b18ece859f153c29c8f9e84e70e0c06c80db04de09ca160c3b105820aea166c2a507060db43618ebb0319093e1b680d901b6072c12742cb888210f438686ff239505763fb876f02ba05840988083143d0b2606c80db0352077a02ec0b505460a5c793805d0d020ab2160c68d1b7e050c038825c837f19dc0df42b78d321a1c7cf87b304f1041e1c1836d0546431411691f903160aec083827e856301a41e78b27219200da156c167078200dc76682b68393072452e42ab88960d6a134c3bd200908ee1c1872b0546062c26d835a846f16ec2db86ea845345dc171420388ce36ca012c4510049072624f8a46833b39940e441418afa15e4613400f801e3b5a031c57d0af22ca202dc9fb09462bf200ec05b00c62b64583804713f62c142be801d02c614e4058813915ce1fd43fb87db1faa1dbc0ce8331054a0e04582857d14f243342e480510d6618fc1b685871fba3c34101814115fd00764fd801d14f22bf411d86b115ce2c142be88c30946012c81a92110fea1fdc33186690da638d47ea876f15fe172435c82c7046e030c11442379c6a2bfc29f84a30505086e070821b06a908a671a8aff0a7e1cac151823b15ce140c58288c3046e47541a9822904d108de11d823715cd0a8625b85470b1109f6236876b04b9025e04b84ab09462d5202dc06300b6283c5a4825116a5093e15b90a2847f18b48c3423581860d6a0fdc5370b35016e031805a833f128c0668459097d02b60b9913880b7011c0cf837d00b638d48e280ad1466104c51840ad9c6a471411d801d06fa163c1288bd112522e0c5e58aa10a7e17a40fd836924323b243f987f50fee014436b86d30cc219943c58fd50ede191c7b382c7047e02b40618234847f1cac151817906a61acc3c18369050e07ec2818229043e064c903870d05320b641274229813e02940509107003e013c15040ad847608fc5c1405b82c6016c51c857d0a720df4764866f1461016e0b1825117a202c41288539008e161c151836d0afa04e490c87f50d9e1f6c114892917062f2c1c08331015a064402d80b5066e09f202dc37d0a7215f4764866524321b4435986b91e1a043402d42299fba2e0a0cfca3b0452058c71a8bdb0a7e067a114ca3b0a72067e5e980550946067a101c57323dd066e03f84ab01f5042689c811d021243820c2c203220d05ae282855e828304340b384bd0335047e2c782288113295c4f6839314cd018e08f81410112018c5048a1914e608ec0b185391fba0734764866f14b9022608f8141011205ac5714089808e08ec0b18089013a061c1f78b0f220a2ca2044c08907de3be42518fdd184d050608f8141141228a453980b1089a27cc1c98a5c8283047c0a08ae315ea02740238187161e061459b428589463be20c2c58f016217a40b1834116510506023814102d72dfc1288b6c8283050404485390b1604e41f781870aa606140b58c05220a30fa0c2cb93220a2e920a0c28d02c611340c287ff0e963f340a04185830e0614128858d180a17a41a08c3e830b30d42c785e9184e0d045fa411f823e06141428a0b00c627dc2c7823b02c614e41978248850b061408f804708a20d8c2be8285117e2b941bb82ab027214e43fa845b00a21d947648fd505261b5436886330e0617c2155c57d089a) (ReplayFast.packedGroup 6 0x5d40b14055803a000c5f387b517b628ec02385591556140c29c81bb177a01fc2558bd300973d3404683cb065a065414881c31b7100960c584db0115007605e805b00aa163c00e839d0f561f2c2f48047004a061c02581bb161e1a5c585404b804a018c0258b1c80ab0ddc00e832b0b1e011c0128055141209242a181bb13f9016e05e858f0102011c2c38025003a2c040fd8b050b2e131c2be8367089a016c4fd8a790b4215240dd87f30fea1fdc7d9808715f221447ea876f0d622b9c0ce854300fe1cc439187250642372c0af86bb0c860ea205ec081004a00745838b2506562cdc2be844d1416012c09192028103009400e858b0a720304040832b06ee0e7412487ab141208d459140818a72030405e8081003a194c023802500b627ec57e90cd160a2b9c2d1857d00a20e043fa87f90c7e3f543e281bb0e462be435983cb221e0e8c196807f0a72168c3fb876f0ff21d7c02381a902c204341f5820d0ad20352040c0c10a72011c012801d0cb63e8405f810d010202f448880f506be0cac1bb81930d0a2c3a07ac0470a7202047d0810d003a009402d870e817b009400e81fb00c60d7c05e40c1808e009400e8b07164a282c1af832b09463be43fa87ff0f1e1d2c1d78335067a0a0409186171e3e3e82040c025003a27ec0c98a0880ab009400e8a090f6a280a012c05501020944023837d0b1e00740a080250a6214e42a181630b2e01ec1ce828d0f46214439886cf048e06ec0038bf51066179c22580898d66005a03dc1bb176500960a08055010209441be858f003a00940b1844d0b2e01ec1ce828d028602243d187ab1582155c42887cb01821cc40c38ba10d9e2fd409f844e80f700942268163008e161c1288aa1050e06ec2a48bb30572021c03f8dd70d3e37e2012c251008e163c012839d02861eac3e581bb030e2fd2012c251004a011c1be858f12522f442be836700a2167c76492190fe61fe407a866b0cca1b440dd875f050e191c5d982b9058e066c03d80a5014216d414f84c5021e04ac07f414180aa0204128804706fa163c00e819f0a7214fc2a1844d17962fbc318835f065612dc0a08c271bce0c34330863f04b1067e02a808104a2163c00e81410452167a040c081008e01542c7801d033e08ac22681e90b3e16842988543093208b4748885510ba3f543a5839d147207b4516422d837628fa0f4c57d03d228e41c989f28457067c02385390272168c2be81bb0391020602a8081003908a63f987ff10a21d2c748839d099902061be858f031e11340cf85e90101067e3f987ff10a21d2c748839d1461063e29c811f83be07341dc40f586ce0df43f987f510a23f5439987310e461c9433586650da21aec2f94055823e00740c783670afa011c11b805502c6113409180f5026a08ac3d587cb0376061c5fb40f58afa011c5e98697033e1fd41148bbc80ab08dc08f801d031e0d9c2be80470b1614e409c81430fe61fd43fc894917a601543e78fd50ebe1f1425181bb0e461c945de86b70d7601fc0cf83cb091a443c07a909d0cce08b211bc11f003a063c1b387b50afa2f6c1158c28823f063c00e8237008e28ec08f81430a8606ec5244237803a063c3da8a66831f063c5398047003a2f9c61a81350b1a089e3d587cb0376089a11ac7cb0509063e00e818f17ce30fc1ba8338845b20543368256845716341ba828d045508a67ea82a0844f18bc2d085a30afa12ea0fdc01d160a1ed457f41ed86ce16220f4c57d14b907961b7871d1fd1064e2be858b06be011c195853902723e8405f82490fea1ffc086833d0f1e3f543a582bf0e4a0cd40c9863f050209120efca390f6a28ca07bc09f017602d411a80f680f701ec06482d283bb13bc2a741cb8a060f2c0e1cdc11b76014c6de86fb06661a2c1ef9087202a036c3aa41bf9e82142c6d58ecb03ba3af20d4c539072e06a20ddc631096e12441d9854d05fa10e403583e3208a070c42c419f80fe150c0cf41aba0ee398c0b841a98b1612ac0fd41a1819a3a120c2c0cd2355060614b8ff082ef0d7c787415d86ca065419682c482870cac1ba8248817b0cac05e4123a416068208ec531044d04662bf81808213007457040b7816e0612083c2970355033e1ab845e81630d940ca80b0817b163c05e4075865201d205ec377084d02c618f8dfc815b06541364089800641ec2d74081811228ca02ece71071e114a02cd0e91de610fa01bc2ef02c1006e2518140800b099c0dd852c8007011c00282fb00050016023800305660074151803705660074001805900360e0c05882b3003a000c1c186cb00b2006c19882a3000a0174084814300e202043bb83bb024615747ae84c9012609fa040c12309f90176159801d00060164386801b9fba1b2c02e82a3000a062c00d405d8b06132c08e8109010213fa00dc5830d960e0c00d817f024615a4114401b87061b2c151801b00ba1ddc04091830212007c03885ac80bb0e0c2c1836d1006048c1168d8702ee13fc02e81070ade1a2c23d405980b2000c159801d0d9602b4151818b0e1a0422056c05900060acc00e8383015a02c60bf85690e1a1572056c2b3003a000c365805906620e0c72d80ad024646347ae40ad8e1a0166159801d00063f742c186cb0706048c151822d049e0b8c72d877700b102063bb84ef05c5016604084fe806f02b40c540058d96)) (q (ReplayFast.packedGroup 6 0x64e0018b9e831f000c5e741898006296a0c3c00314dd056e0018b168287000c590414180062c0a09cc00316d504be0018c008247000c5f241218006307a08fc003188d04760018a70822b000c59a411380062b4a088c003180503fe0018bf281fb000c5f640f78006291207ac00316b103560018b0c8183000c55840bd80062df461e8c46815b000c6188efb16d502760018a8d15a20e44562404580062ac45ac8c01008a2e4204bc225023a025c0f584011f5d025e20691ea8113373c7b780ed1c7101de0738e7880db000c5538195169d018e0018aa7052228da02ac0e501d203c46ca4051800636d2010c003142e0084537404585260112025c4650f0e088a023c0e71b7501161b383870756155c154403785261924054833f1e4100a60018276804b000c01440218fc2298a00ec003032a2a5a00dc0031865001e100836b00ee03f41204003800e000c023801d0ab2012c00d8021004a150c01b81bb012e2d6c17a8a84806f06ec50840258036000c0238021000e00940dd80970089008600d804b008e00742ac8007000600dc29f8a1515162da401082930946082a01bc04b0036011c00e8559000e000c012847f00432dc4547802116d9009600d804b003a011c2ac80070006278450c828f08b500862bc81d28037001c00180470042006c2a181bb1689006e02580210036011c00e8559000e000c5418b4916a241f4251869700a21fe431f875f03762d147a6808d00fe0a447a4809f043a06b434f8db88043001c00180250036012c2c78047003a156400380030042058c46f8b4b15062d245a8907d238a17a425180510fea1fe43fb86470c863f543af876f1ece1ad402a8b3906f613743b2866900c613045a2807f01aa00dc06580c7022a1c8202ac01b000e011c00e80031692128c2ac80c115050086025801b0b1e011c00e8559000e000c46f8b4b15062d245a8907d0bd2128c02887f90fee008432386430ebe1dbc36a86d1098201f41418f490196031c052822102560442025c0070006286c5b78b5316fe027434b4045813a168a012c53f1695006e0038003141d001e023801d004a0cac00d807b000e163c1bb839d0f461e943d588511faa1f2c78986cf008a15f412491d1027214c435981631eea131c09e803921c101160258025000e0e743d587cb008e006c0228187094606ec5fa404b804a001c2c7839d0f46214478986cf0f561f2c00e804700f6006c77c85a302c614c42638597210a091c045803904d101160128007073a1eac3e58047003606ec0e48189148d001e00e804700f6006c2ac802506be012c2be805502c6131c2cb81bb0a92001c7d98833008a11243d2806d1faa091c04491d080ab15f419581390ffe1d2c90483348097011c00e801b0ab200941958ad514e630d4149858d044e0cd200dc01d008e1564012835f06560934025858f06ee0e746f387a30f4a1eac4288fd50f963c4c2f485fb00360154056857d1f6e474434b86330bae1adc4c486dc815b011c00e801b02c600942ac804b0b1e0e743d587cb00aa061c2f487a90ebe0e0c0018ac7184e2fec14984a3096e03dc05640558096163c195835f1bce0e743d188511e2617ec36787ab0f9617a43d28fd506ee000c08f81cd110a295c4f68a650a6229047db91d10c62191c35986b70e220a9c41b90ef0665006e012801d008e1564025839d0f561f2c1bb858f031e04e400d8ef880970cac02580bd0f6a2b2402a8c28817b30d42c68c3f15aa056c2f440b3870606440de87550d220c62043c5970732113a03dc0d909b5015614992030d2d012e53387b514e501168ed8003008a28aa012c0470b0e0074025857d06ce156405980550a6214e42a18163010e131c03d86970fea3f5439186b3243e13ec1de811b0b2e009415d40878f6a000c0239215096e2f2c2518fc715450156059801d008e1564025836700aa15f42c785870b3e1fd47ea87230d6602f40dd8007057203d40b18549098e3f5c2cb921f0242046c0b38833010e062c23585de81eb02cc02a804b003a011c2ac80bd06ce15f42c7859f0fea3f5439181bb05721fdc3b7800301ea011c7a6808d01030cb403e808081eb140c5508a9d079601fc7a6808d065a13a415e81cb034636f206ac07f0946086a05ec3670afa163c2cf87f51faa1c8c35d87f70ede1fe43af80510f6a011c00e89311546190c1c18bcb094602f40b1859701aa2e141bd832109ba1d9433485eb00c62ed403f91f702c204a40968113047202842da406387ce018a06acbcb094603061798c56817b1ed41b38bcb0946014432189310afa163c2cf87f51faa1c8c3fb876f0ff21e04196807d09d21c4c0ca82910506044c087812f03ee07cc06385f90c1902ce02587b5008e02cc2a18a33037628b2059c1df003a011c2ac8003037628b44f28f4d011a0cb40418081832a36ec02dc70d1b81012e023805b0376001c5dd854300962f7c263854917a2127c2d187f70ede28e42cb8fb310662e2c224832103de0252025c05b008e06ec5dd8543003a156455480030a0628e403f84ab00962f42031c5c5096e152c3188fbc80b701542c78bd90a7e045c2f487f70ede13a451c405597ce0d9c3da857d008e161c00e8bdb1476016c5c6832100aa058c5e986970fea1fdc7ea876f0e461acc2cb81bb1fae2ef42a180b280b72f9c3da8bdb00aa) (ReplayFast.packedGroup 6 0x39540a48e58812f080c32f8149029a3692041c2e5010605240a98db081073ae474b814d1b4d01ee04b8443002d01d60a3814f029636a202ed0e521ce09d202dc3cb002d0146000855900bd01161c181731cb5010e07880eb1c8900e607380e31b11009607480ef1c21008e83981fa804310f40ec801680330094000c259023a000401080231fba08a400c86b3030e15fc15991bc8033096408e800104ee008401180d3054e0722000c02100460cc4152836d06fe3aec0c685bd0042008c198836d054a0b7c0008043003204ec24b40238046072408e818704b20d8c03a828306f60084028832504a60ab404c86d904a208ec0b14023830e0964141830f004207fc13b87a310a20832010c25903be00841148205030d0086011811b023a01d40108f9504b2077c195835f0312379c330866f04ee080414b82d08047061c12c81df06560d7c08e83770b0a00841c487a51faa01d46f38fa104a216048e886b31fae034401180af031219bc13b402184b2077c1af832b023a0ddc1c487a51faa008412c81df0656047401c80d106ee07240ca8187013209447a681bb002e0234022853b0106016a01cc11d04b2077c0c380390b6208a201cc18704b204741bb805d0392077c19584c701820264128813d026e01ec00f8039077a152480240c184b204741bb81df06560d7c1c487a310a206242ca8f130d9e367a02ec1c904ee062412c81df065608cc3d188511d220472022c017011a0a2a00bc1ef03c203dc012811106ee0ebc3d1885101ea0d7c097823700ba086c2cb80ff1d221654363812b0052035439886610a92131c1c186cf048e14948438181018201148ab86b301fa01ec00b412f83c204441bb83af0f46214410e811103c203dc0128377075e1e8c42882b902ea058c2c98731025e1ea43c080f5015e0234060805f00fa455c0ca81f701fa07cc30e8f4d035e36dc040870d0a0e06fc7188dbc843b03fc74880d4842b0cbc19681d2841f0ddc04c412b83de08ac08881e10b6200a2087c12b053e043c2628734841b04747488188838304e40ca81ac83730d8c1b481a280a3009412c828306c60c941b983850f461e944288fd5023a39c40b1818900a209dc0ff823b03923c84128411f83f60d7c0f4401d803a08fa03ac5950311018e0c780cd0281017e14a8062805308b41058187005207340dc820d023e0e0c03a80c323aa070402f81bc83830a5c1008e5a80eb082c0c381c100ea06f20e0c05f030d01d603a80e181c209a208fc19f023e082c0c38273051a01420dcc653023d06ae1268289038246220bbc381062a0c440b981c480a33a4442e874b20460cd4014805081c301f414a91170f521d7c16280f8814b045c29a84e880eb01d432d807d052a00940e6832b0ab23e8405f858704e6067c08681770f521e9c3af876f01c203e40ac812f0932049c48882eb1e0643b439b85a901ba0286158817e80eb156413980cd033d017e0cf91170f521d7c8688269035600940e68195041e01f414a819f0932427c02f8273053203346dc90ad1cb9017e01281cd032a01f414a832b06be0e0c88b87a50f521e0c3af878103e606bc02f80f3043e030c0fc82cb04fd017e03e8025039a06541958295222e1ea43c081f303ee1e9c3b787a50f1e1e0c25080a1014a17e4097819506560d7c14281bb043a045c15f815900ea0a7c02f8469229506ae01281cd032a083c03e829506563d2407c809f0122029406180cd019609b40d587810f52445a0d5c2730706161c03e81cd03ee07cc30e85f9035e06e4199827d0d1612dc13f86df069a06aa0dcc28505d2315c0dc84b702c61de4097811f0b2608541e5853b053e043c09584c50a261d9c3f242cb8cc2047c363819e8593139c08f42c5893a067a127c45720be444412742c185e216fc749814f1d5d0af615e814106fa048a15ec37706ea045207ac0f5065607ba15cc0f503de08ac08885b1025d0ade38b8715023d02661b0809907110ace1488259051209da158c34923810766158843b03b21662158c43b056210041f48df6856337c41fa8fa6839f0dcc0e742ad86ee364205bc2e720220f7405b801106b50aae0fc8345062d080e155820302ae05546d042ab9b5e3b840a98e9485530484089801b234a047a011c28303be194c08e4003817e00940e9820b000608947d08559004611cc0b140238702315c01187908007196c0c789110ab205040668fa1021a048c3378175004a074c0f781630006123438387d0854f0e4c0c442a3869647c2109c3631ddd000e00182128363000c0d841e180060782150c0030f410a4e0018bae836b000c0da429180063672147c00322490a1e00188ac850b000c4e442838006289a13bc003140d09ce0018b3284e3000c46642698006307212cc003146d095e0018c0a84a3000c528424f800612d2124c0030a8909160018af2847f000c59f423980062e6211bc003172108d60018b88845b000c5d6422b80062fe2114c00314c5089e0018c10844b000c5eb421d800630ea10dc00317f908360018c408417000c5f141fb80062f120f7c003177107b600188f483d7000c54641e980062d8a0efc003142d074e0018b4e839b000c5bd41cb80062df20e4c00313e1070e0018a96837b000c56841ad80062afa0d4c003156d068e0018aa6833f000c618419d8006264a0cdc0031849))) (q (q (ReplayFast.packedGroup 6 0x1b54320810f0982029c11040418032085486f8000807f000424c81fb031e01f401f8063028203e43ac87cf095e048a01fc019031e1a7c000803f005f0e0c000807d03a60cb46868dcf00820dbc057820122de0d7401788048083074c0d1876b0bb100fe19980af034601b4025820a807707a409a815a8067064c11c8465038500ae0a081fb031e18240914025800e000200ac6cf010d004e0c780631d46048a008c0a50eda0462003c05f052202bc00c80110566017c1008007050205e406d836f0026005405c81e5048208bc015867f1fe1004e02f836f056600440bc8107000d0046159805f0402001c1408019070601041b78b2704f615b41ae8011012e19fc12140078566017c100803f00a2001c279802502e6059c2884007836a017c1598281000e20140288042800f08040da80130022001c1e7836f0481009624c8033009e009401d816702e6153403a4025804a00ee1408499036a010a012c025017e017a012c1b509320a0401d8531004a00cc021816700a9009607480ef00c20094402803d1c3205240b98e1e80c313cc85f806702ce026201dc0e901de013c030803b1d0e13cc723403b81de10dc01d80251c9201941e781e31c4900ee21b80e909e600ec74487b303ae39d2030c0f1009e378c030842d060237940f18dba80c3126414080610042433c12e4061850212640218033115e0acc02f80190706080448a816d1fe219ec121404f809e014600c8332809f01440278077036a01660468de100af03fc07e825680ab05cc03a40518972013e02882b280830e0c72d817e800f010c003833280670a04019403f85020e0c8b78033803206d41998054805f00ec01f82a2805b096c0004009806636e40168ebf00120534782402d806636e40048f0502a6055c74d8efd005a013c017402d805a3c040208f0700123c142838058809f00b478080411e0e3bcc7758605006636e402b80091e0a013c77f811d025e1eec3df8ffd0fd2428409b8f0909a20b5c39b402f80123c140198db9005a3c040208f071de63bac3028057009e3bfc08e802f2042140c030402f805a3c040208f071de63bac30280331b72015c0048f05009e3bfc08e802f00c304bc03587ba805b002478280331b72013c77f811d00823c1c20e805302a63a6c0b38e2308ae00cc6dc80091e0a013c77f811d00823c1c20e80731e8600cc6dc80091e0a055c77e804f1dfe04740208f07005a140c06a84d700c101ae7fe90a100c31c14784404f80823c1c2f080331b720024782804f00c2105c780815302ae3a6c77e8049078e134437c8f0b1e6e141c3df87e9026d01860198db900120184782404f80823c1c0198db900123c14027806181ce108478040598df23c2a027c3b3006636e40048f0502a63a6c08080192049010602080331b72002478280d10c3a0c0c0f880591df901060198db900123c1430e815302ae3a6c77e804902020c0c0388305200229f400f820705a100ce020806100661064067804f08ee058a027d14900650106030803308323c042188f070bee010406780091e0a3bf40a781551d7e3a6c02787bf0fd204dc268801920e1013e067804f00a6018406f812a80673bfc067806100123c140198e2300d63c0406080e50f7e1fa409b84d90bb50396067804f00a601840048f05026604ac75f80df891205cc72e40c18066388c0358f01007618143d98eea80d701ac85f40339dfe033c027805300c20024782803308ae030472e806501aa13648648e9a81ab035409b40c1809e014c04f90db009e014c030824b01823c042128f0681ab1f9c09d40cf819e3afc027850302e6002a067c06100123c142848f01084a1064899804f0a06079a027c0091e0a018421a8f07009e3bf40ed8eeb02aa43e474d404f80c210ac77f841f1e0210d478380cf0736018421a8f07083e3c042fb842b1dfe0024782880f101a3ff43dc87af025e3a6c02790c8819f002478285030a12033c017c0091e0a141c284802f1e15033e6748ebe80c3002478280611e02039478380d50d32014a030d0dd00d60024782860b1e0e044479c8efe805f0c2475f4009805e00242198060801300bc0048f01084601866dc87091e0e07c406f400980123bfc029870907920084067800b00c213cc71140618e12018478340cf8a9600ba004c02f085e36e43868efd0296054475f8e9b00320022017c7091e0e00bc6dc80eb1e0203dc01787091e0e36e4067805302363bfc0758f010c9a062423584710a3205140ee8e9a83131c24783802f1b72046c77f8e330311037e3868efc805f1c24783802f01be014a07bd23b1d7d037e07b80df1dfe44ac7804189828a3a6a0c3ce91015e056a023c0530016011c72f418181c603b46c74085810a36fc4028728828f444c14a823c827b0f9c311413b87ce0eb209bc3e7049104be1f383d282570f9c1e640178822005a08ec405002d046e20380168223100c00b40ff894e005a07ec4a1002d03de1ff801681eb14ec00b40eb87f6005a073c3f9002d03961fb801681bf0fcc00b40d587e2005a069c3ed002d03462078016819f103400b405da01e0172060c3ff049d025e1a880ce8113150400b400d801a14242838eda80ff3b54006850b1f0501de03f801680eb01d404b405580aa039403b8dce80870224021919680eb01d4101403981be00e47628e108133) (ReplayFast.packedGroup 6 0x69435f8070802b002c30b8fa11cc217b442080710b6e02da009c1170d7a02243b8815c8023085407a8dcf0e1a375a006c0110e1a1bdc00640119eda0044769400d801a01fa008c5090a1e3dc437a8f7a8017006400881210002004403e800b04ae047c0fd81e90052315c0618007042a0ddc1c287a30f5221443af80f900ae004c748815a8027095c2ca81fb18ae036413485b1055a005411340118052002c62b80c30002001c10a801100f242b401f80af0372008c19a87a50f523f543af80f323da03e2008c011004a18c400580290022152c37483c3027e05d462b80c3000201ec812803f0106127401d805f040a066a008c0290016000410a808d00ee03fc25c8de10e1a05d4374813f18ae435404183c300de1dd4812807a8017000403e8163000e085400581d303d200440f681cd039616041b183771e6a06dc10786d10daa139c8de82130f5218cc3228781058e118414d8265101e14d409e83d1006a07da008c1e9000201f407a80ff039a072c2c083771e6a06dc10981470f521e9c22e87c50ede005c28780608017004c08f81fb000201f40b18029000e085413481210022164c79a81b7044e379c36787a30f52161433088510ebe1e04015809f00a2095c033818702b606a40ca81f703e618740d78177005e15341ca80530066021401e800b22d205c40b9834b0c2500ce0df8173030100be000808d00ae03d4104402b83f601f40a380f30916095a009c163002600a200dc20b00220892009c02b0002004c24e819f042a0004003802b0026017c19a87a90f021d7c3d2810f1faa127403e8581006e47b4392804101e618cc0d680af0036050c12a80c503e6065c019402b86be0d9c105401380fa001c10a801300560cd486f81470f4a028c05480a71faa043c022824d015e06f414381130b0200bc8e886450c823cd435b86d50bd615542da8823019619ca022c215000e0cd43d4875f0f4a043c03e8147014e028c86f801b008a16040178641006501161398609033d00ce19a87a51faa474432286b71e6a1b540198067019609c43714033833a050c26080c9044100ae105802f0c92068c057802a8027001c10a8033005e192402081a3015e0af40094041800e085419a87a90ebe139c08980af0037010400d40338592082a017c07d0b021c94425884f0ebe1d2c86580f9066a068c057806280530ccc0008007042a01f401780510066013c02280290076017c2e987a30f521e543c0805500b212740d883e11b8d01660ad854b23ce462a02ac001215a450402a8257030a056a02ac373053a01f424e81b1033a050c17c82f703e607d473a85f5025a04a40cb8199027a03142344029842a0ccc000807d00a2013c01985030052378485691411d0a3d7c2e68063036604240ad85810a9618c408a8f9b1f3a16c48de81370ba2204409e404f80b20002022c04f03f608540008007066601f4017803303d2174c3d2878f053a047c01480450352065405882bf0d661af4086833b044d01161c1802f0b2e000403e8333000e08541b782970402152c6868dcf008a1e5c16d404f842a0004003833300fa00bc01980290b02013c02b803b00be12742e987a51faa152c00d820f237a02b40d686b30b0a131c19d8f9506de1edc0b3875c809f0e0c028800100fa1c5400382151ede34946f082970372008c83c8373039e39143d187a901521e543af81eb01f20a74061850123aa049c34482aa8067014401480010472064c24e8f6f1bc2013c01982970f9a070c00e87890445013e0c98001048a42b40d0402f800201f41998007042a058c028802f009e3a3402587a30f5221443af80550472064c89a824480ab0144000807d026239c402a8de119d23b7a027c23500c6017c0988e8502e63b7a017c051005200040038215009e00bc14b8022809f00a438a829300961e8c3d287a710a21f1c3b7803302de39c409081cb003601542c08635088e1644692816a806700a411c8193006612740274023834601b401140719ba2374c0698dd880d70af489d806900d60ca40ca809c80d704240e68139042a019a034c113032a072a033c3630bc901968438ea7205e38c43aa406181ea01dc0af405f83f612740c740558242127400d4051804a12e2027c2971edd00fe070820a807704e424e81e8804b12dc012803f0002006410a803b0d3e013c1b784990d260cd47f487a9013e1212027c4b7004a00fc000801900761a7c83d821509321a1c19a87a50f521d7c3c082b705520e0c03e90df028e030c13c827b035e07e40f981f503061754018804f04ae432c0d6404f86ee1654363866301960ab4334813d101e203423081650d4a0d1a01dc69f0075012e0e3838506c60732020d161022900ee00c84b700020854012803f093200ec12b8139028604d403e87a90f4e1d7c3b790cb01f203ec0d680c3013e0dbc0208c5702c602940cd858502e2043427481590a16006c79a819e80830ccc0c981ab1b9e01a4191403b896e000400c8025007e1264020815b007601f406691ac8083000403e8019096e000410a8025007e126402081d5003208546e780011b26031c06580cd0095010600c84b700020854012803f0932107c8568041018e032c066804b1eda123c3438f76809709c400c8109042a00041998c5702c609cc15e81150b02071c8de8f3507421e9435b86bb028e)) (q (ReplayFast.packedGroup 5 0x427c0048003042a00943858f870baa00c400d8eb10666315c0b181830b0e05c41a58349003e035c0348f8b0daa0e7c09e8305001e2032014c00d0016000400380110046004c84f8009042a00941998c5702c6000c3858587003605c41a58349003e035c01480691c82383c72185d50daa074409e8e37101a43943dc84ad1c7500a600680230006002c00080070022004c84f8009042a009438580e31d020ccc62b8163005a161c00d817106960d2400f80d700d23a0c36a83a50bba1ecc1db8e7a804b38e47b780e31cf1008e00585870022000c009801b02e20d2c1a48695003d003600585870022000c009801b02e20d2c1a4801f0d2a002c0098011213e000400382150006008c183856f0b0e0edc00d804d215a05cc0b8834d06920094014854b001a058a014c4390e160b02012c42300ba10a41604023801620140b985870022000c009801b02e20d2c1a4801f0002001c34a821500861c3410b401fa1da3c0c16a82eb076e007c14c8577000205fc0c88dbf0051007e17583b705aa3c0c0008023003e00940168dbf02fd009684f8001000e002403682eb0766036c03540238f2e042c0b9825a8037002c001801b07661cdc15a82c3076e41c4092816900260044000858700463c0c2408573004a096c0bc80dd0e8609bc31886a0804b0a641c1874304c205fa011c3b3076e04940828103058641c41da80010ca2008c2b6817b02fa08c4016825f004a00a615083330071009604783188047000400382ff0d2a316468980ed18f9006e008800b05d60054161800b0022004c84f80030002001c34a86310432152c01090e50605005e00d81d2802b002c0dd80028027004400580bf0026196c1754013801600440018fa1017e16a41db83b320e240942ac865b03fa37fc05040038016004c10a8fa1021a02fc00080770022161c00180fd031e04e42ac865b0286120409a84490f4e1dbc0b0815901ea02240938163012a066a001c00b002608540008077011a00440038de106660e047d080bf0002161c2ac865b03fa000c15e90ed05d6012c02487a903221d7c8ba40138016000403b808d0022427c00a805301fa0a3c09c81ad033e36ec0098333033605d40b180f501010056036801506ee01a200ac001002a0a640e080fd00da01dc0468011000e08540258de10f520ccc3af80f90186315c0b1805b00ca37ca00ac00b0022427c0008077011a001c6ea800901fa0702008c001000e00940468077042a1a7c6e783330702005400b800900da00040128077011a001c10a869f1b9e0ccc1c08015002e0024034849906ee012c3d4875f01f2030c62b801102c5005e3bb8e57034e) (q (ReplayFast.packedGroup 3 0x6e009800b0002002400a85870022000c0068167017602d414c8631001e058c00b907b070605b484f8007076a11e4237801b003a06440bf856922420f8c002801f0046098c04d40238dee1ca200fc38306261d3404981c4803b41ec199804700d2084400e401b876a18c41c1817b04c209ac133818b0d4e0abc0558027066a1e947ea80bd1bb60ab4367861b016610542e0400f8706165c2a5835b01160aec2798e6908de01ea004c00b0026004484f8001000e0024036821520f6003404f806906ee0e1403e87a90ebe03cc07d806900da41ec0e0848b0d8d00360118001000e00440148e3d001a39f4048800b0026) (ReplayFast.packedGroup 2 0x6410a800b0026002414c800d016a02ec0b38011213e000c2c38631001e006c00084f304d6099c06d802107ca185405983331b6d000600d800b0002004c00480150b0e0044001800d02ce02ec05a82990c62003c0b180170706427c003801d032205fc2b483712242035c34080050ea9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32777 : (runProg 6 (evenMask 217) (s32777,get4 s32777 0) p32777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s32777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z5781 u112 112) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6861,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z4019 u72 72) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1201,(R Z5430 u127 127),Z1201,Z1201⟩,⟨Z1974,Z6060,Z1974,Z1974⟩,⟨(R u120 Z2870 120),Z7112,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4466 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5536 u96 96),Z1388,Z1388⟩,⟨Z2188,Z6428,Z2188,Z2188⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7503,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z830,(R Z4616 u126 126),Z830,Z830⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5654 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3512,Z7653,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,(R Z4840 u72 72),Z1117,Z1117⟩,⟨Z1852,(R (R Z5816 u126 126) u127 127),Z1852,Z1852⟩,⟨(R u20 Z2644 20),Z6946,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z250,(R Z4325 u96 96),Z250,Z250⟩,⟨(R u29 Z1266 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2037,Z6128,Z2037,Z2037⟩,⟨(R u120 Z2889 120),Z7206,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4517 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u12 Z1416 12),(R (R Z5561 u103 103) u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2225,Z6496,Z2225,Z2225⟩,⟨(R Z3180 u64 64),Z7525,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4646 u103 103) u127 127),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5685 u103 103) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6748,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,(R Z4861 u72 72),Z1142,Z1142⟩,⟨Z1869,(R (R Z5855 u112 112) u126 126),Z1869,Z1869⟩,⟨Z2742,Z6976,Z2742,Z2742⟩⟩,⟨⟨(R Z296 u72 72),Z4373,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,(R (R Z5486 u103 103) u126 126),Z1329,Z1329⟩,⟨(R u45 Z2090 45),Z6208,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2970 u60 60),Z7309,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z558,(R (R Z4536 u96 96) u112 112),Z558,Z558⟩,⟨(R u29 Z1475 29),(R Z5596 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2257 12),Z6548,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3327,Z7546,Z3327,Z3327⟩⟩,⟨⟨(R Z983 u84 84),(R Z4688 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1760,(R Z5718 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,Z7810,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1177,(R Z4883 u72 72),Z1177,Z1177⟩,⟨Z1946,Z5993,Z1946,Z1946⟩,⟨Z2787,Z7085,Z2787,Z2787⟩⟩,⟨⟨Z356,(R Z4426 u96 96),Z356,Z356⟩,⟨Z1356,(R Z5516 u112 112),Z1356,Z1356⟩,⟨Z2158,Z6357,Z2158,Z2158⟩,⟨(R u124 Z3028 124),Z7346,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4571 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,Z7582,Z3397,Z3397⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4800 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1814 u103 103),(R (R Z5742 u96 96) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6831,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z4824 u72 72) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R Z5790 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4023 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1206 20),(R Z5435 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1984,Z6072,Z1984,Z1984⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7122,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4475,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5542,Z1396,Z1396⟩,⟨Z2198,Z6444,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7509,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4621 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5658 u96 96) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2382,Z6720,Z2382,Z2382⟩,⟨Z3534,Z7662,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1122,(R (R Z4847 u72 72) u126 126),Z1122,Z1122⟩,⟨Z1856,(R (R Z5822 u103 103) u127 127),Z1856,Z1856⟩,⟨(R u124 Z2662 124),Z6950,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z263,(R Z4338 u103 103),Z263,Z263⟩,⟨(R u93 Z1287 93),(R (R Z5462 u96 96) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6144,Z2045,Z2045⟩,⟨(R u113 Z2928 113),Z7210,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4521 u96 96) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u20 Z1424 20),(R Z5570 u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2238,Z6508,Z2238,Z2238⟩,⟨Z3228,Z7531,Z3228,Z3228⟩⟩,⟨⟨(R Z932 u84 84),(R Z4654 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,(R Z5693 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2491 49),Z6757,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3617,Z7739,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R (R Z4867 u72 72) u127 127),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5922,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6986,Z2754,Z2754⟩⟩,⟨⟨Z306,Z4381,Z306,Z306⟩,⟨Z1336,(R Z5493 u127 127),Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6224,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z7313,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4549 u96 96) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),(R (R Z5600 u96 96) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2271 124),Z6564,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨Z988,(R (R Z4701 u112 112) u126 126),Z988,Z988⟩,⟨Z1765,(R (R Z5724 u96 96) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2520 113),Z6810,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,Z7844,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z4889 u72 72) u112 112),Z1181,Z1181⟩,⟨Z1950,Z6004,Z1950,Z1950⟩,⟨Z2804,Z7089,Z2804,Z2804⟩⟩,⟨⟨Z363,Z4435,Z363,Z363⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨Z2162,Z6372,Z2162,Z2162⟩,⟨(R u124 Z3035 124),Z7390,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4588 u127 127),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1509 29),(R Z5625 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z6632,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3410,Z7625,Z3410,Z3410⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4804 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1819,(R Z5753 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6837,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R Z4828 u72 72),Z1101,Z1101⟩,⟨Z1840,(R Z5797 u112 112),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6890,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4031 u72 72) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1213 20),(R Z5442 u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1998,Z6088,Z1998,Z1998⟩,⟨(R u120 Z2879 120),Z7174,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4494 u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1408,(R Z5551 u103 103),Z1408,Z1408⟩,⟨Z2210,Z6460,Z2210,Z2210⟩,⟨(R u124 Z3102 124),Z7514,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R Z5667 u112 112),Z1659,Z1659⟩,⟨(R u45 Z2393 45),Z6735,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7669,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1132,Z1132⟩,⟨Z1860,(R (R (R Z5830 u103 103) u112 112) u126 126),Z1860,Z1860⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6955,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4351 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1304,(R Z5468 u112 112),Z1304,Z1304⟩,⟨(R Z2053 u56 56),Z6164,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2942,Z7230,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z522 12),(R Z4525 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1443 124),(R Z5576 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z7535,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4668 u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,(R (R Z5707 u126 126) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2500 49),Z6771,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3632,Z7749,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,(R (R Z4871 u72 72) u112 112),Z1155,Z1155⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z7029,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z322 u15 15),(R Z4403 u112 112),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1345,(R (R Z5501 u112 112) u126 126),Z1345,Z1345⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,⟨Z3011,Z7320,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z579 12),Z4556,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R (R Z5606 u96 96) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4705 u112 112) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1788,(R (R (R Z5730 u96 96) u103 103) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4008 u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1192,(R (R (R Z4897 u72 72) u112 112) u127 127),Z1192,Z1192⟩,⟨Z1961,Z6020,Z1961,Z1961⟩,⟨(R Z2809 u56 56),Z7093,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z372,Z4443,Z372,Z372⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨Z2178,Z6392,Z2178,Z2178⟩,⟨(R u124 Z3082 124),Z7492,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4592 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1553,(R Z5636 u126 126),Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,Z7636,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4808 u72 72) u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1823,(R Z5762 u103 103),Z1823,Z1823⟩,⟨Z2575,Z6842,Z2575,Z2575⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z4836 u72 72) u126 126),Z1108,Z1108⟩,⟨Z1848,(R Z5805 u126 126),Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6906,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4044 u72 72) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5452 u126 126),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2030,Z6116,Z2030,Z2030⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7181,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4511 u127 127),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1412,(R Z5557 u126 126),Z1412,Z1412⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7520,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z898 20),(R (R Z4632 u103 103) u112 112),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5675 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2446,Z6741,Z2446,Z2446⟩,⟨Z3578,Z7689,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R (R (R Z4857 u72 72) u96 96) u126 126),Z1137,Z1137⟩,⟨Z1865,(R Z5841 u126 126),Z1865,Z1865⟩,⟨(R u113 Z2719 113),Z6971,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4364 u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1322,(R Z5479 u126 126),Z1322,Z1322⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6192,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2963,Z7265,Z2963,Z2963⟩⟩,⟨⟨Z554,(R Z4531 u96 96),Z554,Z554⟩,⟨(R u29 Z1471 29),(R Z5587 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2249 12),Z6540,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩,⟨⟨Z962,(R Z4673 u112 112),Z962,Z962⟩,⟨Z1753,(R (R Z5712 u96 96) u112 112),Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6794,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,Z7776,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1170,(R (R Z4877 u72 72) u103 103),Z1170,Z1170⟩,⟨Z1940,Z5984,Z1940,Z1940⟩,⟨(R u120 Z2773 120),Z7057,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u127 127),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,(R Z5510 u96 96),Z1350,Z1350⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨Z3018,Z7336,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4564,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5612 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6596,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3392,Z7570,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4730 u126 126) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1801,(R (R Z5736 u96 96) u126 126),Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6823,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R Z4015 u72 72),Z141,Z141⟩,⟨Z1197,(R Z5420 u96 96),Z1197,Z1197⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z7107,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4451 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1382,(R Z5532 u96 96),Z1382,Z1382⟩,⟨Z2184,Z6412,Z2184,Z2184⟩,⟨(R u124 Z3087 124),Z7496,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4603 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1564 29),(R Z5642 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6668,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7640,Z3500,Z3500⟩⟩,⟨⟨Z1042,(R Z4814 u72 72),Z1042,Z1042⟩,⟨Z1827,(R Z5769 u112 112),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6856,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R Z4819 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R Z5782 u112 112) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4020 u72 72) u103 103),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1202 20),(R Z5432 u96 96),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1975,Z6061,Z1975,Z1975⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7116,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4467 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R (R Z5537 u96 96) u112 112),Z1391,Z1391⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7504,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4618 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5655 u96 96) u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2360 109),Z6696,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3528,Z7658,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R (R Z4841 u72 72) u103 103),Z1118,Z1118⟩,⟨Z1853,(R Z5817 u103 103),Z1853,Z1853⟩,⟨(R (R Z2649 u56 56) u60 60),Z6947,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z251,(R Z4326 u96 96),Z251,Z251⟩,⟨(R u29 Z1267 29),(R Z5457 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2039,Z6132,Z2039,Z2039⟩,⟨(R u49 Z2895 49),Z7207,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4518 u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u20 Z1418 20),(R (R Z5564 u103 103) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z7526,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z929,(R (R Z4647 u103 103) u127 127),Z929,Z929⟩,⟨Z1712,(R (R Z5686 u103 103) u127 127),Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u64 64),Z6752,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R Z4862 u72 72),Z1143,Z1143⟩,⟨Z1870,(R (R Z5856 u112 112) u127 127),Z1870,Z1870⟩,⟨Z2743,Z6980,Z2743,Z2743⟩⟩,⟨⟨Z300,(R Z4377 u96 96),Z300,Z300⟩,⟨Z1330,(R (R Z5487 u103 103) u127 127),Z1330,Z1330⟩,⟨(R u45 Z2095 45),Z6212,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2975 124),Z7310,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4546 u96 96) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5597 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2260 12),Z6552,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩,⟨⟨(R Z984 u84 84),(R Z4690 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1761,(R Z5719 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,Z7821,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3990 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1178,(R (R Z4884 u72 72) u112 112),Z1178,Z1178⟩,⟨Z1947,Z5996,Z1947,Z1947⟩,⟨Z2801,Z7086,Z2801,Z2801⟩⟩,⟨⟨Z357,(R Z4427 u96 96),Z357,Z357⟩,⟨Z1357,(R Z5519 u126 126),Z1357,Z1357⟩,⟨Z2159,Z6360,Z2159,Z2159⟩,⟨(R u124 Z3029 124),Z7353,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4572 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5620 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,Z7606,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4801 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1088 93),(R (R Z4825 u72 72) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,(R (R Z5791 u103 103) u112 112),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6879,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4025 u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1207 20),Z5436,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1987,Z6073,Z1987,Z1987⟩,⟨(R u120 Z2876 120),Z7145,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4479,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1402,(R Z5543 u103 103),Z1402,Z1402⟩,⟨Z2199,Z6449,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7510,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4622 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5661 u96 96) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z6723,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,Z7665,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R Z4848 u72 72) u127 127),Z1124,Z1124⟩,⟨Z1857,(R (R Z5823 u103 103) u112 112),Z1857,Z1857⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6951,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z268 u14 14),Z4347,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1292 93),(R (R Z5463 u96 96) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6148,Z2048,Z2048⟩,⟨(R u113 Z2933 113),Z7211,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4522 u96 96) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1425 12),(R Z5571 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,⟨Z3229,Z7532,Z3229,Z3229⟩⟩,⟨⟨(R Z933 u84 84),(R Z4655 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,(R Z5697 u127 127),Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6765,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,Z7741,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R (R Z4868 u72 72) u103 103),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5956,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2755 u56 56),Z6994,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z307,Z4386,Z307,Z307⟩,⟨Z1341,(R Z5494 u112 112),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6240,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z7314,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4550 u96 96) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R Z5601 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2276 124),Z6572,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,Z7553,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4702 u112 112) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1770,(R (R Z5725 u96 96) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6811,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3677,Z7846,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4003 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,(R (R Z4892 u72 72) u126 126),Z1184,Z1184⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨Z2805,Z7090,Z2805,Z2805⟩⟩,⟨⟨Z365,(R Z4437 u103 103),Z365,Z365⟩,⟨Z1368,Z5523,Z1368,Z1368⟩,⟨Z2171,Z6376,Z2171,Z2171⟩,⟨(R Z3051 u127 127),Z7489,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4589 u103 103),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5627 u103 103) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),Z6636,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z7633,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4805 u72 72) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1820,Z5754,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,(R (R Z4830 u72 72) u103 103),Z1102,Z1102⟩,⟨Z1845,(R Z5800 u126 126),Z1845,Z1845⟩,⟨(R u113 Z2614 113),Z6893,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4032 u72 72) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1215,(R Z5443 u96 96),Z1215,Z1215⟩,⟨Z1999,Z6092,Z1999,Z1999⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7176,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4495 u112 112),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨Z2211,Z6464,Z2211,Z2211⟩,⟨Z3105,Z7515,Z3105,Z3105⟩⟩,⟨⟨Z883,(R (R Z4629 u103 103) u112 112),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5670 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z6736,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3569,Z7671,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R (R Z4852 u72 72) u96 96),Z1133,Z1133⟩,⟨Z1862,(R (R (R Z5831 u103 103) u112 112) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z6956,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4352 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1307,(R Z5471 u126 126),Z1307,Z1307⟩,⟨(R Z2055 u56 56),Z6180,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2946,Z7231,Z2946,Z2946⟩⟩,⟨⟨(R Z538 u15 15),(R Z4527 u96 96),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z5579 u112 112) u126 126),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨Z2243,Z6528,Z2243,Z2243⟩,⟨(R Z3235 u64 64),Z7536,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u20 Z945 20),(R Z4670 u127 127),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1749,(R (R Z5709 u96 96) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2502 49),Z6772,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3633,Z7761,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R (R Z4874 u72 72) u126 126),Z1158,Z1158⟩,⟨Z1930,Z5976,Z1930,Z1930⟩,⟨(R u120 Z2764 120),Z7039,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z323,(R Z4404 u112 112),Z323,Z323⟩,⟨Z1347,(R (R Z5502 u112 112) u127 127),Z1347,Z1347⟩,⟨Z2144,Z6256,Z2144,Z2144⟩,⟨Z3012,Z7332,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z580 12),(R Z4558 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),(R (R Z5607 u96 96) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4706 u112 112) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,(R (R (R Z5731 u96 96) u103 103) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6820,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R (R Z4903 u72 72) u126 126) u127 127),Z1193,Z1193⟩,⟨Z1962,Z6024,Z1962,Z1962⟩,⟨(R Z2810 u56 56),Z7095,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4447,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1376,(R Z5527 u112 112),Z1376,Z1376⟩,⟨Z2180,Z6396,Z2180,Z2180⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7493,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4593,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1554 29),(R Z5637 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,Z7637,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1010 20),(R (R Z4811 u72 72) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1824,(R (R Z5763 u103 103) u112 112),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R (R Z4837 u72 72) u127 127),Z1111,Z1111⟩,⟨Z1849,(R Z5806 u127 127),Z1849,Z1849⟩,⟨Z2626,Z6910,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4046 u72 72) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R Z5453 u127 127),Z1254,Z1254⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7203,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4512 u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1413,(R Z5558 u127 127),Z1413,Z1413⟩,⟨Z2220,Z6480,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7522,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,(R (R Z4642 u103 103) u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5678 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),Z6742,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,Z7705,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R (R (R Z4858 u72 72) u96 96) u127 127),Z1138,Z1138⟩,⟨Z1866,(R (R Z5845 u112 112) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z6973,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4365 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1323,(R Z5480 u127 127),Z1323,Z1323⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨Z2964,Z7285,Z2964,Z2964⟩⟩,⟨⟨(R u79 Z555 79),(R Z4532 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1472 29),Z5589,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2251 12),Z6541,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3320,Z7542,Z3320,Z3320⟩⟩,⟨⟨Z979,(R Z4675 u112 112),Z979,Z979⟩,⟨Z1755,(R (R Z5715 u96 96) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6795,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3644,Z7789,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,(R (R (R Z4878 u72 72) u103 103) u112 112),Z1172,Z1172⟩,⟨Z1941,Z5988,Z1941,Z1941⟩,⟨(R u120 Z2776 120),Z7082,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4419 u127 127),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨Z2152,Z6280,Z2152,Z2152⟩,⟨(R Z3020 u60 60),Z7341,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4567,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5615 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z6601,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,Z7571,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4731 u126 126) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1811,(R (R Z5737 u96 96) u127 127),Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6827,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4016 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1198,(R Z5423 u103 103),Z1198,Z1198⟩,⟨Z1971,Z6052,Z1971,Z1971⟩,⟨(R u120 Z2867 120),Z7108,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4452 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1383,(R Z5533 u96 96),Z1383,Z1383⟩,⟨Z2185,Z6416,Z2185,Z2185⟩,⟨(R u124 Z3088 124),Z7497,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4604 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5645 u112 112) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4815 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R Z5772 u126 126),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6857,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R Z4820 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R Z5788 u126 126) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6866,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4021 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1203,Z5433,Z1203,Z1203⟩,⟨Z1976,Z6064,Z1976,Z1976⟩,⟨(R u120 Z2873 120),Z7120,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4470 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5540 u96 96) u126 126),Z1394,Z1394⟩,⟨Z2192,Z6436,Z2192,Z2192⟩,⟨(R u124 Z3093 124),Z7505,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4619 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5656 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6713,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3531,Z7660,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z4842 u72 72),Z1119,Z1119⟩,⟨Z1854,(R (R Z5818 u103 103) u112 112),Z1854,Z1854⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6948,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z259,(R Z4327 u96 96),Z259,Z259⟩,⟨(R u93 Z1281 93),(R Z5458 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨(R u49 Z2908 49),Z7208,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4519 u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5565 u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2236,Z6501,Z2236,Z2236⟩,⟨(R Z3182 u64 64),Z7527,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4648 u103 103) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,(R Z5691 u126 126),Z1723,Z1723⟩,⟨(R (R Z2461 u16 16) u64 64),Z6753,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3615,Z7734,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R Z4863 u72 72) u112 112),Z1144,Z1144⟩,⟨Z1871,(R (R Z5862 u126 126) u127 127),Z1871,Z1871⟩,⟨Z2751,Z6984,Z2751,Z2751⟩⟩,⟨⟨Z303,(R Z4378 u96 96),Z303,Z303⟩,⟨Z1333,(R Z5489 u112 112),Z1333,Z1333⟩,⟨(R u45 Z2096 45),Z6216,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2976 124),Z7311,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4547 u96 96) u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R Z5598 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2263 u60 60),Z6556,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3331,Z7548,Z3331,Z3331⟩⟩,⟨⟨(R Z985 u84 84),(R Z4691 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1762,(R (R Z5720 u96 96) u112 112),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6806,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,Z7825,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,(R (R Z4887 u72 72) u126 126),Z1179,Z1179⟩,⟨Z1948,Z6000,Z1948,Z1948⟩,⟨Z2802,Z7087,Z2802,Z2802⟩⟩,⟨⟨Z359,(R Z4428 u96 96),Z359,Z359⟩,⟨Z1358,(R Z5520 u127 127),Z1358,Z1358⟩,⟨Z2160,Z6364,Z2160,Z2160⟩,⟨(R u124 Z3033 124),Z7370,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4583 u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5623 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3401,Z7612,Z3401,Z3401⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4802 u72 72) u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1817 u103 103),(R (R (R Z5746 u96 96) u112 112) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1091,(R Z4826 u72 72),Z1091,Z1091⟩,⟨Z1837,(R (R Z5794 u103 103) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6887,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4027 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1209,(R Z5438 u112 112),Z1209,Z1209⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7154,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨Z1406,(R Z5546 u112 112),Z1406,Z1406⟩,⟨Z2203,Z6452,Z2203,Z2203⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7512,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5662 u96 96) u127 127),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),Z6724,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3540,Z7667,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z4849 u72 72) u96 96),Z1127,Z1127⟩,⟨Z1858,(R (R Z5826 u103 103) u126 126),Z1858,Z1858⟩,⟨(R u120 Z2666 120),Z6952,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4349 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1293 93),(R Z5465 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u56 56),Z6152,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2934 113),Z7215,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4523 u96 96) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5572 u112 112),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨(R Z3232 u64 64),Z7533,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z934,(R Z4656 u112 112),Z934,Z934⟩,⟨Z1734,(R (R Z5700 u112 112) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z6767,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3619,Z7742,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z1148,(R Z4869 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5960,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2756 u56 56),Z7009,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z310,(R Z4401 u112 112),Z310,Z310⟩,⟨Z1343,(R Z5497 u126 126),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6244,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z7315,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4551 u96 96) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1486 93),(R Z5602 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2282 124),Z6573,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4703 u112 112) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1786,(R (R Z5726 u96 96) u103 103),Z1786,Z1786⟩,⟨Z2522,Z6812,Z2522,Z2522⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4006 u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R (R Z4893 u72 72) u127 127),Z1187,Z1187⟩,⟨Z1956,Z6012,Z1956,Z1956⟩,⟨Z2806,Z7091,Z2806,Z2806⟩⟩,⟨⟨Z366,(R Z4439 u103 103),Z366,Z366⟩,⟨Z1369,(R Z5524 u103 103),Z1369,Z1369⟩,⟨Z2176,Z6380,Z2176,Z2176⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7490,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4590 u103 103),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5630 u103 103) u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2320 109),Z6640,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,Z7634,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4806 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1821,(R Z5756 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6840,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z4831 u72 72),Z1105,Z1105⟩,⟨Z1846,(R Z5801 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2615 113),Z6894,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4042 u72 72) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1218 20),Z5445,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2001,Z6096,Z2001,Z2001⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7177,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4496 u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1410,Z5553,Z1410,Z1410⟩,⟨Z2212,Z6468,Z2212,Z2212⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4630 u103 103) u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),Z6737,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3572,Z7680,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R (R Z4853 u72 72) u96 96),Z1134,Z1134⟩,⟨Z1863,(R (R (R Z5837 u103 103) u126 126) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6957,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4362 u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1316,(R Z5473 u103 103),Z1316,Z1316⟩,⟨(R Z2056 u56 56),Z6184,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2952,Z7240,Z2952,Z2952⟩⟩,⟨⟨(R u79 Z550 79),(R Z4528 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1468 29),(R (R Z5580 u112 112) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),Z6533,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,Z7537,Z3317,Z3317⟩⟩,⟨⟨Z953,(R Z4671 u127 127),Z953,Z953⟩,⟨Z1750,(R Z5710 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6777,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,Z7769,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z4875 u72 72) u127 127),Z1167,Z1167⟩,⟨Z1936,Z5980,Z1936,Z1936⟩,⟨Z2770,Z7042,Z2770,Z2770⟩⟩,⟨⟨(R Z324 u15 15),(R Z4414 u126 126),(R Z324 u15 15),(R Z324 u15 15)⟩,⟨Z1348,(R (R Z5508 u126 126) u127 127),Z1348,Z1348⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨Z3016,Z7334,Z3016,Z3016⟩⟩,⟨⟨(R u12 Z581 12),(R Z4559 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R Z5609 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4707 u112 112) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1799,(R Z5732 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6821,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,Z5418,Z1195,Z1195⟩,⟨Z1963,Z6033,Z1963,Z1963⟩,⟨(R u120 Z2817 120),Z7096,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4449 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1380,(R Z5530 u126 126),Z1380,Z1380⟩,⟨Z2182,Z6404,Z2182,Z2182⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7494,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4599,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1555 29),(R Z5638 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6660,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3496,Z7638,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4812 u72 72) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1825,(R (R Z5766 u103 103) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6849,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z4838 u72 72) u96 96),Z1114,Z1114⟩,⟨Z1850,(R (R Z5809 u112 112) u126 126),Z1850,Z1850⟩,⟨Z2628,Z6918,Z2628,Z2628⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4047 u72 72) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1255 29),(R Z5454 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2034,Z6124,Z2034,Z2034⟩,⟨(R u120 Z2885 120),Z7204,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z495,(R Z4515 u96 96),Z495,Z495⟩,⟨Z1414,(R Z5559 u103 103),Z1414,Z1414⟩,⟨Z2223,Z6484,Z2223,Z2223⟩,⟨Z3176,Z7523,Z3176,Z3176⟩⟩,⟨⟨Z926,(R (R Z4643 u103 103) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5679 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),Z6744,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3591,Z7706,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R Z4859 u72 72),Z1139,Z1139⟩,⟨Z1867,(R (R Z5846 u112 112) u127 127),Z1867,Z1867⟩,⟨Z2731,Z6974,Z2731,Z2731⟩⟩,⟨⟨Z292,(R Z4367 u127 127),Z292,Z292⟩,⟨Z1327,(R Z5482 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6204,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4534 u96 96) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1473 29),(R Z5590 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z6543,Z2253,Z2253⟩,⟨Z3325,Z7543,Z3325,Z3325⟩⟩,⟨⟨Z980,(R Z4676 u112 112),Z980,Z980⟩,⟨Z1756,(R (R Z5716 u96 96) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3645,Z7797,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,(R (R (R Z4881 u72 72) u103 103) u126 126),Z1173,Z1173⟩,⟨Z1943,Z5989,Z1943,Z1943⟩,⟨Z2779,Z7083,Z2779,Z2779⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4422,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,(R Z5513 u103 103),Z1354,Z1354⟩,⟨Z2156,Z6352,Z2156,Z2156⟩,⟨(R Z3021 u60 60),Z7344,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4568,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5616 u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2305 45),Z6604,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3394,Z7572,Z3394,Z3394⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4732 u126 126) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1812 u103 103),(R (R Z5738 u96 96) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6829,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4017 u72 72) u103 103),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1199,(R Z5426 u112 112),Z1199,Z1199⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7110,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4463 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5534 u96 96) u103 103),Z1384,Z1384⟩,⟨Z2186,Z6420,Z2186,Z2186⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7501,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u80 (R u79 Z760 79) 80),(R Z4614 u126 126),(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5646 u112 112) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6680,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3506,Z7644,Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4816 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1829,(R Z5774 u112 112),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6858,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),(R (R Z4821 u72 72) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5789 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4022 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1204,Z5434,Z1204,Z1204⟩,⟨Z1983,Z6068,Z1983,Z1983⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7121,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4472 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5541 u96 96) u127 127),Z1395,Z1395⟩,⟨Z2197,Z6440,Z2197,Z2197⟩,⟨(R u124 Z3094 124),Z7506,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4620 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5657 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6719,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3533,Z7661,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R (R Z4844 u72 72) u112 112),Z1121,Z1121⟩,⟨Z1855,(R (R Z5821 u103 103) u126 126),Z1855,Z1855⟩,⟨(R u120 Z2660 120),Z6949,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z260,(R Z4328 u96 96),Z260,Z260⟩,⟨(R u93 Z1286 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z6140,Z2043,Z2043⟩,⟨(R u113 Z2927 113),Z7209,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,(R Z4520 u96 96),Z512,Z512⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5567 u112 112),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2237,Z6504,Z2237,Z2237⟩,⟨Z3183,Z7529,Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),Z4651,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,(R Z5692 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2490 49),Z6756,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3616,Z7735,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R (R Z4866 u72 72) u126 126),Z1145,Z1145⟩,⟨(R u45 Z1873 45),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,Z6985,Z2752,Z2752⟩⟩,⟨⟨Z304,(R Z4380 u96 96),Z304,Z304⟩,⟨Z1335,(R Z5492 u126 126),Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6220,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z7312,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4548 u96 96) u126 126),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R Z5599 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2270,Z6560,Z2270,Z2270⟩,⟨Z3333,Z7550,Z3333,Z3333⟩⟩,⟨⟨(R Z986 u84 84),(R Z4692 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,(R (R Z5723 u96 96) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,Z7835,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3999 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,(R (R Z4888 u72 72) u127 127),Z1180,Z1180⟩,⟨Z1949,Z6001,Z1949,Z1949⟩,⟨Z2803,Z7088,Z2803,Z2803⟩⟩,⟨⟨Z360,Z4431,Z360,Z360⟩,⟨Z1359,(R Z5521 u96 96),Z1359,Z1359⟩,⟨Z2161,Z6368,Z2161,Z2161⟩,⟨(R u124 Z3034 124),Z7377,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4584 u126 126),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1507 29),(R Z5624 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3403,Z7614,Z3403,Z3403⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4803 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1818,(R (R (R Z5752 u96 96) u126 126) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6835,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z4827 u72 72) u96 96),Z1095,Z1095⟩,⟨Z1838,(R (R Z5795 u103 103) u127 127),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6889,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4030 u72 72) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1212 20),(R Z5441 u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1996,Z6084,Z1996,Z1996⟩,⟨(R u120 Z2878 120),Z7165,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u12 Z462 12),Z4491,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1407,(R Z5549 u126 126),Z1407,Z1407⟩,⟨Z2209,Z6456,Z2209,Z2209⟩,⟨(R u124 Z3098 124),Z7513,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5666,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),Z6734,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3564,Z7668,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3845,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z4850 u72 72) u96 96),Z1128,Z1128⟩,⟨Z1859,(R (R Z5827 u103 103) u127 127),Z1859,Z1859⟩,⟨(R u124 Z2668 124),Z6953,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z270,(R Z4350 u112 112),Z270,Z270⟩,⟨(R u93 Z1299 93),Z5466,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2052,Z6156,Z2052,Z2052⟩,⟨(R u113 Z2939 113),Z7227,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4524 u96 96) u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z5575 u126 126),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨(R Z3233 u64 64),Z7534,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z936,(R Z4667 u126 126),Z936,Z936⟩,⟨Z1735,(R (R Z5701 u112 112) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z6768,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3620,Z7748,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1154,(R Z4870 u72 72),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5964,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z7017,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4402 u112 112),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1344,(R Z5498 u127 127),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6248,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4552 u96 96) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1488 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6576,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3373,Z7555,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4704 u112 112) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1787,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1787,Z1787⟩,⟨(R u49 Z2523 49),Z6818,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4007 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1190,(R (R (R Z4896 u72 72) u112 112) u126 126),Z1190,Z1190⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨Z2807,Z7092,Z2807,Z2807⟩⟩,⟨⟨Z369,(R Z4440 u103 103),Z369,Z369⟩,⟨Z1370,Z5525,Z1370,Z1370⟩,⟨Z2177,Z6388,Z2177,Z2177⟩,⟨(R u124 Z3081 124),Z7491,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4591 u103 103),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5631 u103 103) u127 127),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2322 109),Z6644,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7635,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4807 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,(R Z5761 u103 103),Z1822,Z1822⟩,⟨Z2574,Z6841,Z2574,Z2574⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R (R Z4833 u72 72) u112 112),Z1107,Z1107⟩,⟨Z1847,(R Z5802 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4043 u72 72) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 Z1231 120),(R Z5449 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2002,Z6108,Z2002,Z2002⟩,⟨(R u120 Z2882 120),Z7180,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4507 u126 126),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,(R Z5554 u112 112),Z1411,Z1411⟩,⟨Z2215,Z6472,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7517,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4631 u103 103) u112 112),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5673,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6740,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1135,Z1135⟩,⟨Z1864,(R Z5838 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,(R Z4363 u126 126),Z283,Z283⟩,⟨Z1321,(R Z5476 u112 112),Z1321,Z1321⟩,⟨(R u120 Z2068 120),Z6188,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2953,Z7241,Z2953,Z2953⟩⟩,⟨⟨(R u79 Z551 79),(R Z4529 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1470 29),(R (R Z5586 u126 126) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨Z954,(R Z4672 u127 127),Z954,Z954⟩,⟨Z1751,(R Z5711 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,Z7770,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1169,(R (R Z4876 u72 72) u103 103),Z1169,Z1169⟩,⟨Z1937,Z5981,Z1937,Z1937⟩,⟨(R u120 Z2772 120),Z7054,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z325 u15 15),(R Z4415 u126 126),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1349,Z5509,Z1349,Z1349⟩,⟨Z2150,Z6268,Z2150,Z2150⟩,⟨Z3017,Z7335,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z585 12),(R Z4560 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),Z5610,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,Z7569,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4708 u112 112) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1800,(R (R Z5733 u96 96) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6822,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3690⟩⟩,⟨⟨⟨Z139,(R Z4014 u72 72),Z139,Z139⟩,⟨Z1196,Z5419,Z1196,Z1196⟩,⟨Z1967,Z6036,Z1967,Z1967⟩,⟨(R u120 Z2820 120),Z7100,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4450 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1381,(R Z5531 u127 127),Z1381,Z1381⟩,⟨Z2183,Z6408,Z2183,Z2183⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7495,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4602 u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1557 29),(R Z5641 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1015 20),(R Z4813 u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1826,(R (R Z5767 u103 103) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,(R Z4839 u72 72),Z1116,Z1116⟩,⟨Z1851,(R (R Z5810 u112 112) u127 127),Z1851,Z1851⟩,⟨(R u20 Z2638 20),Z6921,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z247,(R (R Z4048 u72 72) u127 127),Z247,Z247⟩,⟨(R u29 Z1260 29),(R Z5455 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2035,Z6125,Z2035,Z2035⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7205,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4516 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u20 Z1415 20),(R Z5560 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2224,Z6488,Z2224,Z2224⟩,⟨(R Z3179 u64 64),Z7524,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4644 u103 103) u126 126),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5682 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6746,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3595,Z7712,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R (R Z4860 u72 72) u103 103),Z1140,Z1140⟩,⟨Z1868,(R (R Z5852 u126 126) u127 127),Z1868,Z1868⟩,⟨Z2734,Z6975,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z293 78),Z4369,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1328,(R (R Z5483 u103 103) u112 112),Z1328,Z1328⟩,⟨(R u45 Z2089 45),Z6205,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2967 u60 60),Z7308,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4535 u96 96) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1474 29),(R Z5593 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2255 12),Z6544,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩,⟨⟨Z981,(R Z4687 u126 126),Z981,Z981⟩,⟨Z1759,(R (R Z5717 u96 96) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3647,Z7798,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3930 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1175,(R (R (R Z4882 u72 72) u103 103) u127 127),Z1175,Z1175⟩,⟨Z1945,Z5992,Z1945,Z1945⟩,⟨(R Z2785 u126 126),Z7084,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z354,(R Z4425 u96 96),Z354,Z354⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨Z2157,Z6356,Z2157,Z2157⟩,⟨(R Z3023 u60 60),Z7345,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4570 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5617 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3395,Z7580,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4799 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1813 u103 103),(R (R Z5741 u96 96) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6830,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4018 u72 72) u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1200,(R Z5429 u126 126),Z1200,Z1200⟩,⟨Z1973,Z6057,Z1973,Z1973⟩,⟨(R u120 Z2869 120),Z7111,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z429,(R Z4464 u126 126),Z429,Z429⟩,⟨Z1385,(R Z5535 u96 96),Z1385,Z1385⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7502,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4615 u126 126),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1590 93),(R (R Z5652 u126 126) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),Z6684,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3510,Z7652,Z3510,Z3510⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4817 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,(R Z5777 u126 126),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6860,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32777 ok32777)
