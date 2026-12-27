import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s20484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 1130512371275055172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14295916691) (lf 2023657)) (node (node (lf 11476787339) (lf 7084369475098456277038) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 13959806990) (lf 134702322458773) (lf 134702322458773)) (lf 9224371956932425629850) (lf 3391773)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400987) (lf 135253084520516) (lf 1400987) (lf 1400987)) (lf 15906676901) (lf 3408225)) (node (node (lf 10478164980977407000588) (lf 1130485979774369812) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1035945575462789254) (lf 69826572574767) (lf 105562780467216))) (node (node (node (lf 1409392645) (lf 7895990176750040891422) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 138005219770486) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14295802005) (lf 115457138711704186634616894)) (node (node (lf 112710479093893) (lf 139649654702126) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642742935) (lf 140747421515796) (lf 105015642742935) (lf 105015642742935)) (lf 6510338079) (lf 3211559)) (node (node (lf 7822230220957885309060) (lf 116561923440716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 135255500439656) (lf 12684992669) (lf 12684992669)) (lf 15638257863) (lf 3482023)) (node (node (lf 8191210140077751713934) (lf 1130504671606538262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027399365) (lf 1657395039200723052) (lf 86871619387416))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (node (lf 1581229) (lf 936831194992132104) (lf 1581229) (lf 1581229)) (lf 15101255893) (lf 141304358904033)) (node (node (lf 96217938911371) (lf 1474612) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 130851950936086) (lf 12416639157) (lf 12416639157)) (lf 15101321425) (lf 3277113)) (node (node (lf 100615985488019) (lf 131955623329876) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 1107999870696734788) (lf 17114341567) (lf 17114341567)) (lf 1908967) (lf 3441023)) (node (node (lf 12282355879) (lf 16845930564) (lf 12282355879) (lf 12282355879)) (lf 12249124504285601153036) (lf 2007157) (lf 112160387203096))) (node (node (node (lf 13355901063) (lf 7822239236948668891180) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 936849886690082824) (lf 16308936883) (lf 16308936883)) (lf 761939) (lf 3547567)) (node (node (lf 114908697043081) (lf 1490998) (lf 114908697043081) (lf 114908697043081)) (node (lf 499755) (lf 13960003622) (lf 499755) (lf 499755)) (lf 133056612319460) (lf 3342663)) (node (node (lf 1261038683667218452) (lf 1130531058946473992) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 46734412161093) (lf 13429734148749316948012) (lf 6346391609265000529936)) (node (node (lf 15637717129) (lf 1130511269750145062) (lf 15637717129) (lf 15637717129)) (lf 132505178579145) (lf 13798700558169410289718) (lf 9371729701549977747484)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 15906218155) (lf 1130538759554515012) (lf 15906218155) (lf 15906218155)) (lf 1089988771796639890) (lf 2007225)) (node (node (lf 24740957921293) (lf 9371765740242601426990) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 140747018862606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321693) (lf 3408159)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 129755660517446) (lf 1548349) (lf 1548349)) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 990878240020267148) (lf 1130494775867523092) (lf 990878240020267148) (lf 990878240020267148)) (lf 40136939708425) (lf 140203773485231) (lf 112159850332176))) (node (node (node (lf 4630683653) (lf 7084369466302363254814) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1130534364192292972) (lf 16040452263) (lf 16040452263)) (lf 65426780905495) (lf 9445881521099734106302)) (node (node (lf 7527046280383705464964) (lf 139649654702126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 9076680871163843870740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114603743) (lf 3391789)) (node (node (lf 47832447000599) (lf 1736788) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592303) (lf 140753461313646) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3342709)) (node (node (lf 10773348927599370608644) (lf 1130531059885998102) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 128106595131529) (lf 16175177937) (lf 95667712540696))) (node (node (node (lf 4764803079) (lf 8855401012569777553438) (lf 4764803079) (lf 4764803079)) (node (lf 16174817453) (lf 90169080578056) (lf 16174817453) (lf 16174817453)) (lf 1761481) (lf 17248821441)) (node (node (lf 783705509597364358) (lf 139650057355316) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953526455) (lf 936849887629606934) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942032) (lf 3375425)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819226783) (lf 1153051260938616940) (lf 12819226783) (lf 12819226783)) (lf 1974505) (lf 6641512492847125954576)) (node (node (lf 127005875364007) (lf 16846225512) (lf 127005875364007) (lf 127005875364007)) (lf 112713566560397) (lf 16443662549) (lf 116558433779736))) (node (node (node (lf 40133315338247) (lf 105564659515436) (lf 40133315338247) (lf 40133315338247)) (node (lf 1089971177462849682) (lf 1044949471886901256) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1810643) (lf 3293449)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 108863999754296) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3539277)) (node (node (lf 10268893333) (lf 1130538755527983112) (lf 10268893333) (lf 10268893333)) (lf 11953940565911115702276) (lf 130307900154029) (lf 6641602564839673528336)) (node (node (lf 1044936279761125512) (lf 1130533259983028262) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 123709085524113) (lf 16577880247) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130533262130511942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12544200348022960848916) (lf 1153056760913526968)) (node (node (lf 42334217805837) (lf 109962840309806) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 101165002326036) (lf 31339772698647) (lf 31339772698647)) (lf 15101305045) (lf 3522847)) (node (node (lf 117108525703317) (lf 131954818023496) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 15570960488) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 3211625)) (node (node (lf 1302559) (lf 1130531059751780372) (lf 1302559) (lf 1302559)) (lf 114912455614661) (lf 1144046262788374702) (lf 1179664))) (node (node (node (lf 11074084997) (lf 9371765731446508404766) (lf 11074084997) (lf 11074084997)) (node (lf 1433773) (lf 1130538762775740532) (lf 1433773) (lf 1433773)) (lf 14430134423) (lf 2105473)) (node (node (lf 17043571204107) (lf 105565196386356) (lf 17043571204107) (lf 17043571204107)) (node (lf 1515577) (lf 1098992668220751892) (lf 1515577) (lf 1515577)) (lf 17114587295) (lf 3408175)) (node (node (lf 84023517546404981246148614) (lf 139652339056726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309023) (lf 7305793459875714990136) (lf 4228309023) (lf 4228309023)) (lf 9076870068535266164902) (lf 3309943)) (node (node (lf 15369412773) (lf 1130538756467507222) (lf 15369412773) (lf 15369412773)) (lf 5167996939) (lf 9445818464107210014928) (lf 7896017195049270280216))) (node (node (node (lf 4765048839) (lf 139648580960286) (lf 4765048839) (lf 4765048839)) (node (lf 1974417) (lf 13959757832) (lf 1974417) (lf 1974417)) (lf 1745097) (lf 3227907)) (node (node (lf 9346855575561) (lf 9371810780636921724982) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526453) (lf 1062963871335940118) (lf 12953526453) (lf 12953526453)) (lf 942183) (lf 3506497)) (node (node (lf 7896026205551489900690) (lf 1130485978969063432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1441187619047702584) (lf 15906726059) (lf 6346382602065745772560)) (node (node (lf 1515687) (lf 16509747227) (lf 1515687) (lf 1515687)) (lf 121509793800333) (lf 16443416757) (lf 7526983236581629083676))) (node (node (node (lf 9740205143286557491204) (lf 131952938975276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 135249326424076) (lf 31339638464533) (lf 31339638464533)) (lf 1827019) (lf 3490065)) (node (node (lf 14161191059) (lf 7822338327135587500096) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 130854232637496) (lf 2056381) (lf 2056381)) (lf 7852564549) (lf 3359063)) (node (node (lf 828746454143238280) (lf 1130494775330652172) (lf 828746454143238280) (lf 828746454143238280)) (lf 1026937276696404100) (lf 1080994218402152620) (lf 6715425569931664982032)) (node (node (lf 11611234443) (lf 1130511270958104632) (lf 11611234443) (lf 11611234443)) (lf 1080987069898653840) (lf 16577781943) (lf 105563585773596)))) (node (node (node (node (lf 872488965) (lf 7527046288075924013086) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 1153059506604736582) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 117112149942421) (lf 2056435)) (node (node (lf 86321394720901) (lf 116559910174766) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 127553281785876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832803997) (lf 3260709)) (node (node (lf 117110136348821) (lf 116561923440716) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 16510484598) (lf 12953559213) (lf 12953559213)) (lf 7986798663) (lf 3195245)) (node (node (lf 855771350710796430) (lf 1130538756333289492) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107132035271) (lf 62129856946281) (lf 7084252369413516525592))) (node (node (node (lf 13221601413) (lf 7896125284738862252062) (lf 13221601413) (lf 13221601413)) (node (lf 1433745) (lf 82472499068936) (lf 1433745) (lf 1433745)) (lf 16577650839) (lf 70926084087873)) (node (node (lf 9961448981879698046982) (lf 7822338320538517733428) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737953542169) (lf 108861718052886) (lf 35737953542169) (lf 35737953542169)) (lf 1585337444088922204) (lf 3424567)) (node (node (lf 87421443301511) (lf 139654083887216) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523341855) (lf 1044949475108126776) (lf 8523341855) (lf 8523341855)) (lf 1621353597059760200) (lf 3219847)) (node (node (lf 1026919682631049348) (lf 16845684774) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128656552321162) (lf 16443662515) (lf 105563317338136))) (node (node (node (lf 10134610055) (lf 98967589650476) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 134149546344456) (lf 7717953587) (lf 7717953587)) (lf 1843353) (lf 3350935)) (node (node (lf 9731956877) (lf 7896125297933001785398) (lf 9731956877) (lf 9731956877)) (node (lf 12953526425) (lf 13959987236) (lf 12953526425) (lf 12953526425)) (lf 1990885) (lf 3293509)) (node (node (lf 13745439023113) (lf 1130504670667014152) (lf 13745439023113) (lf 13745439023113)) (lf 1441222253865320504) (lf 59930564993069) (lf 85771570872336)) (node (node (lf 15637733513) (lf 17181925504) (lf 15637733513) (lf 15637733513)) (lf 8707854109071898132620) (lf 69826975031351) (lf 94568469331996))) (node (node (node (lf 10268844169) (lf 117659287601196) (lf 10268844169) (lf 10268844169)) (node (lf 99517816152213) (lf 8781325797102559870990) (lf 99517816152213) (lf 99517816152213)) (lf 2056403) (lf 3277079)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 13960249412) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 3359067)) (node (node (lf 1302683) (lf 1130484879860072462) (lf 1302683) (lf 1302683)) (lf 12027736550504451858438) (lf 1080994217999302828) (lf 98965710602256)) (node (node (lf 1053937981860438154) (lf 1130533261190987832) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 5839167571) (lf 17249001717) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 155653) (lf 1277980) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 138002669535300) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309215443) (lf 2023609)) (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 127552879132686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810525) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 8855401031261475225664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056363) (lf 140750642741316) (lf 2056363) (lf 2056363)) (lf 16443547845) (lf 3440993)) (node (node (lf 10478164998020038606868) (lf 10403086356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 126458200121478) (lf 140203907735787) (lf 105562780467216))) (node (node (node (lf 2483134469) (lf 95668115193886) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 1130534363923857512) (lf 11745452199) (lf 11745452199)) (lf 121510330671253) (lf 115457138711704186097745982)) (node (node (lf 112711552966797) (lf 116559910174766) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 936849887495389204) (lf 135801968320663) (lf 135801968320663)) (lf 8523604055) (lf 3260711)) (node (node (lf 1237015) (lf 139651667968076) (lf 1237015) (lf 1237015)) (node (lf 864795044384964764) (lf 140753058660456) (lf 864795044384964764) (lf 864795044384964764)) (lf 15638257831) (lf 3539315)) (node (node (lf 1315079681447600132) (lf 1130511268676403222) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 128107132035269) (lf 1657395039200706664) (lf 6641602569237720039448))) (node (node (node (lf 1006706695) (lf 1294366) (lf 1006706695) (lf 1006706695)) (node (lf 1417361) (lf 8559964864919107715080) (lf 1417361) (lf 1417361)) (lf 1761493) (lf 141304358772929)) (node (node (lf 96217938911367) (lf 139650057355316) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107974297) (lf 135249997512726) (lf 101717107974297) (lf 101717107974297)) (lf 17248821471) (lf 3359035)) (node (node (lf 118208171532435) (lf 139652204838996) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292335) (lf 1044949476047650886) (lf 12819292335) (lf 12819292335)) (lf 16175145189) (lf 3506559)) (node (node (lf 12282290311) (lf 13288824902) (lf 12282290311) (lf 12282290311)) (lf 114912724082885) (lf 64329148440629) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 7896026213243641315372) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 936856483759947784) (lf 12282388627) (lf 12282388627)) (lf 778315) (lf 3383707)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (node (lf 1007677) (lf 130853024677926) (lf 1007677) (lf 1007677)) (lf 1876069) (lf 3457353)) (node (node (lf 1261038683667202056) (lf 1130533257969762312) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 46734143692805) (lf 13429734148748914294828) (lf 6715326490739862650896)) (node (node (lf 1515657) (lf 1130512369261789222) (lf 1515657) (lf 1515657)) (lf 132506252353741) (lf 13798732086115580952630) (lf 6715425576528734748700)))) (node (node (node (node (lf 1138821) (lf 9371900838335818137628) (lf 1138821) (lf 1138821)) (node (lf 11611185293) (lf 1153059506470518852) (lf 11611185293) (lf 11611185293)) (lf 1744981) (lf 2105577)) (node (node (lf 42333143965709) (lf 105564793733166) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 82473304375316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6241820749) (lf 3440927)) (node (node (lf 117108525670547) (lf 9372026958916594040896) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 130855172161606) (lf 4362575925) (lf 4362575925)) (lf 1892455) (lf 3539297)) (node (node (lf 990895282651873428) (lf 1130504671472320532) (lf 990895282651873428) (lf 990895282651873428)) (lf 57729259986953) (lf 140203773452463) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 7527091324072197799966) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 1130537662727225452) (lf 16040452239) (lf 16040452239)) (lf 12618104422856248672278) (lf 9445881521099733975230)) (node (node (lf 7527046286980976582794) (lf 7896026217641687826484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 936857584076898324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321375) (lf 3457325)) (node (node (lf 47830836371475) (lf 139652204838996) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 135256305746036) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 3211639)) (node (node (lf 12148121765) (lf 1130533258909286422) (lf 12148121765) (lf 12148121765)) (lf 15638077641) (lf 17248952553) (lf 6715425574329711493144))) (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (node (lf 16174653585) (lf 101164197019656) (lf 16174653585) (lf 16174653585)) (lf 1761433) (lf 1157564758318907584)) (node (node (lf 783713206245908618) (lf 105565330604086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515703) (lf 936856484699471894) (lf 1515703) (lf 1515703)) (lf 843877) (lf 3408193)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 17114325167) (lf 1908937) (lf 7822104113566684741648)) (node (node (lf 1035927981531652230) (lf 15838961772) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 121510062301381) (lf 16443662517) (lf 131951596797976))) (node (node (node (lf 40133852274697) (lf 105564659515436) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 1107999866670202888) (lf 1482805) (lf 1482805)) (lf 1810635) (lf 3326217)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 13960151096) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 3391829)) (node (node (lf 10268893321) (lf 1130481581190922252) (lf 10268893321) (lf 10268893321)) (lf 1026937276964864197) (lf 132507057823917) (lf 94567664025616)) (node (node (lf 1400875) (lf 1130534359494672422) (lf 1400875) (lf 1400875)) (lf 132506252353681) (lf 17114783975) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 139648446742556) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1130534361642156102) (lf 1433647) (lf 1433647)) (lf 12544308438262509879316) (lf 1040507)) (node (node (lf 86321394720907) (lf 109962840309806) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508519) (lf 107762072190996) (lf 65424767508519) (lf 65424767508519)) (lf 15101305037) (lf 3178789)) (node (node (lf 117110136316053) (lf 1638472) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 15839395948) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 3260777)) (node (node (lf 10551960965571011592206) (lf 1130533258775068692) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13490512069) (lf 1144046262788341934) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (node (lf 11745468561) (lf 78074452492296) (lf 11745468561) (lf 11745468561)) (lf 14967038151) (lf 70927023743073)) (node (node (lf 17043571204103) (lf 7822284277342989189172) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737953558581) (lf 91269531746326) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3506479)) (node (node (lf 84023517546408279848181766) (lf 131956428636256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8523341879) (lf 936856486981173304) (lf 8523341879) (lf 8523341879)) (lf 1908841) (lf 3342711)) (node (node (lf 99517413499013) (lf 1153059503383511062) (lf 99517413499013) (lf 99517413499013)) (lf 1486246156249423882) (lf 7986913395) (lf 98966247473176))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 16174817425) (lf 127552476479496) (lf 16174817425) (lf 16174817425)) (lf 1745049) (lf 3260675)) (node (node (lf 1224988445433233416) (lf 109963377180726) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515701) (lf 9445804904922567524374) (lf 1515701) (lf 1515701)) (lf 1594336947366314084) (lf 3522881)) (node (node (lf 7896026202252887867526) (lf 10402988040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11806492703664705601592) (lf 16040943819) (lf 6420169578360718196752)) (node (node (lf 1368201) (lf 16510050422) (lf 1368201) (lf 1368201)) (lf 8707854109071898132676) (lf 1103514964915290292) (lf 8855148809891132719132))) (node (node (node (lf 9740205143287027277830) (lf 1409068) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325255864357) (lf 1153035863212425228) (lf 64325255864357) (lf 64325255864357)) (lf 2056415) (lf 3522833)) (node (node (lf 12013723795) (lf 112163071557696) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 135252279214136) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 3424599)) (node (node (lf 237595) (lf 1130531059214909452) (lf 237595) (lf 237595)) (lf 1026937276964839556) (lf 8855504637150434525356) (lf 7084360451406527102992)) (node (node (lf 15772000427) (lf 1130512370469748792) (lf 15772000427) (lf 15772000427)) (lf 1080987069898621072) (lf 16577650871) (lf 7822284264148849655836)))) (node (node (node (node (lf 1409359877) (lf 94568603549726) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 138004548681836) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14832804037) (lf 2056427)) (node (node (lf 95118293082253) (lf 117659421818926) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 129752305074196) (lf 101717107859607) (lf 101717107859607)) (lf 14832738461) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 131955086458956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559197) (lf 17181573248) (lf 12953559197) (lf 12953559197)) (lf 7986798631) (lf 3244397)) (node (node (lf 999886538786652302) (lf 10403102742) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012103) (lf 70926084202605) (lf 85772107743256))) (node (node (node (lf 11074183301) (lf 112160789856286) (lf 11074183301) (lf 11074183301)) (node (lf 1974447) (lf 6124994647185017716744) (lf 1974447) (lf 1974447)) (lf 135804116164759) (lf 17249067249)) (node (node (lf 87420906365067) (lf 112162266251316) (lf 87420906365067) (lf 87420906365067)) (node (lf 1405154423445291032) (lf 13959872534) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1585337444088922204) (lf 3522871)) (node (node (lf 100615985504407) (lf 2080894) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575607) (lf 1098992670636671032) (lf 12953575607) (lf 12953575607)) (lf 1621357445551800392) (lf 3416479)) (node (node (lf 1368103) (lf 12349300792) (lf 1368103) (lf 1368103)) (lf 1679437) (lf 16577880275) (lf 7822284261949826400280))) (node (node (node (lf 11208351879) (lf 98967589650476) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158069854226) (lf 135249057988616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1646745) (lf 3449251)) (node (node (lf 9731956873) (lf 112162400469046) (lf 9731956873) (lf 9731956873)) (node (lf 1515673) (lf 135250937036836) (lf 1515673) (lf 1515673)) (lf 1925351) (lf 3162439)) (node (node (lf 31337759301653) (lf 1130511267736879112) (lf 31337759301653) (lf 31337759301653)) (lf 1441222253865304120) (lf 62129722466349) (lf 7822122127965194256400)) (node (node (lf 1515685) (lf 1130504672546062372) (lf 1515685) (lf 1515685)) (lf 8707854107422429315212) (lf 13798732086116386390102) (lf 8855211860285916020764))) (node (node (node (lf 7379382255801213173892) (lf 131952938975276) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702322573477) (lf 91268994875406) (lf 134702322573477) (lf 134702322573477)) (lf 1728667) (lf 3424537)) (node (node (lf 29139004497941) (lf 1572928) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 127556503011396) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3391835)) (node (node (lf 1269907) (lf 1130494775464869902) (lf 1269907) (lf 1269907)) (lf 126458200129735) (lf 1957999) (lf 9371756716550672252944)) (node (node (lf 1417261) (lf 1130534360702631992) (lf 1417261) (lf 1417261)) (lf 7718215763) (lf 2023669) (lf 112160655638556))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (node (lf 11068532865973856010252) (lf 1130531062973005892) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 14430134419) (lf 2105589)) (node (node (lf 7453250302387237781643) (lf 8855256906177794457646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 130851414065166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321749) (lf 3473693)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056347) (lf 13960265798) (lf 2056347) (lf 2056347)) (lf 16443547813) (lf 3473761)) (node (node (lf 10478164998020038606860) (lf 16845537300) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1646665) (lf 140203907735783) (lf 8855337954478412857360))) (node (node (node (lf 4630618117) (lf 98966650126366) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 1130537662458789992) (lf 11745452175) (lf 11745452175)) (lf 134704470204565) (lf 115457101795695841518534718)) (node (node (lf 6346382602072256233604) (lf 117659421818926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010591510958326464662) (lf 7305793440084505690132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054815) (lf 3309863)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 135255768875116) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3195253)) (node (node (lf 1315106069726666756) (lf 1130512368188047382) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 15638012101) (lf 132507192107217) (lf 94568200896536))) (node (node (node (lf 1543577607) (lf 139648580960286) (lf 1543577607) (lf 1543577607)) (node (lf 1974445) (lf 8707538817509052563464) (lf 1974445) (lf 1974445)) (lf 1843415) (lf 17248952545)) (node (node (lf 6420178585566483398790) (lf 116560312827956) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 140747555733526) (lf 12416639157) (lf 12416639157)) (lf 15101305041) (lf 3522875)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 1107999870830952518) (lf 12819292319) (lf 12819292319)) (lf 1908965) (lf 3539327)) (node (node (lf 15503646887) (lf 16845946950) (lf 15503646887) (lf 15503646887)) (lf 130306155323595) (lf 1675403390463279156) (lf 1245208))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 8707745983091911983112) (lf 16308953267) (lf 16308953267)) (lf 104576584825608356753915930) (lf 3178761)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (node (lf 516139) (lf 135251071254566) (lf 516139) (lf 516139)) (lf 7315726437) (lf 3244363)) (node (node (lf 84122774184073) (lf 1130534357481406472) (lf 84122774184073) (lf 84122774184073)) (lf 11953940561512800755716) (lf 132507057873101) (lf 7526983229984559317008)) (node (node (lf 1908921) (lf 138002669289510) (lf 1908921) (lf 1908921)) (lf 123709085556881) (lf 17114783987) (lf 7084360458003596869660)))) (node (node (node (node (lf 1204357) (lf 8855401011470265925660) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 138002669551686) (lf 15906218149) (lf 15906218149)) (lf 64327135043605) (lf 2105529)) (node (node (lf 42334217707533) (lf 105564793733166) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 936831195797438484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820701) (lf 3473695)) (node (node (lf 86321931657349) (lf 139650862661696) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 135253218738246) (lf 4362575917) (lf 4362575917)) (lf 7449944167) (lf 3162467)) (node (node (lf 990895282651873420) (lf 1130511268542185492) (lf 990895282651873420) (lf 990895282651873420)) (lf 57729259970569) (lf 1144046262788374758) (lf 117657408552976))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 1130537662861443182) (lf 131403384971407) (lf 131403384971407)) (lf 14430134471) (lf 9445881521099197104318)) (node (node (lf 7527046286980976582788) (lf 8855256909476329340980) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651826838) (lf 1044949472692207636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114587351) (lf 3522861)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 140753863966836) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 3252619)) (node (node (lf 15369347237) (lf 1130534358420930582) (lf 15369347237) (lf 15369347237)) (lf 14027399305) (lf 16175145169) (lf 7084360455804573614104))) (node (node (node (lf 2617434119) (lf 9371909846634584522782) (lf 2617434119) (lf 2617434119)) (node (lf 1581201) (lf 107761266884616) (lf 1581201) (lf 1581201)) (lf 1843413) (lf 3187075)) (node (node (lf 783713206245908614) (lf 8855301946572114755638) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639129) (lf 936857584211116054) (lf 12416639129) (lf 12416639129)) (lf 876645) (lf 3440961)) (node (node (lf 118209782145159) (lf 139654083887216) (lf 118209782145159) (lf 118209782145159)) (lf 17114325151) (lf 7449976939) (lf 83572547584016)) (node (node (lf 1368229) (lf 16846258284) (lf 1368229) (lf 1368229)) (lf 130306155323589) (lf 16443547861) (lf 139648178307096))) (node (node (node (lf 9739988966106397196292) (lf 9371810775139363586092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638579237) (lf 13959790604) (lf 31339638579237) (lf 31339638579237)) (lf 2056413) (lf 3326223)) (node (node (lf 10134659219) (lf 9372026953419035902006) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 127555697705016) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3424597)) (node (node (lf 10268876937) (lf 1130484879725854732) (lf 10268876937) (lf 10268876937)) (lf 954875284611965060) (lf 132507057627309) (lf 95667175669776)) (node (node (lf 3154485291) (lf 1130537658029604902) (lf 3154485291) (lf 3154485291)) (lf 1008921229187940496) (lf 17114783959) (lf 100066027552796)))) (node (node (node (node (lf 80273610948740) (lf 6641602572536254922782) (lf 80273610948740) (lf 80273610948740)) (node (lf 34637770711055) (lf 1130537660177088582) (lf 34637770711055) (lf 34637770711055)) (lf 14295916741) (lf 1007731)) (node (node (lf 95118293049483) (lf 112161863598126) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 108861583835156) (lf 65424767508503) (lf 65424767508503)) (lf 15101304989) (lf 3195173)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 15973613678) (lf 4094009373) (lf 4094009373)) (lf 7449927751) (lf 3309929)) (node (node (lf 10551960982613777399830) (lf 1130534358286712852) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128106595147973) (lf 1144045712696983726) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (node (lf 16174669997) (lf 81372987424776) (lf 16174669997) (lf 16174669997)) (lf 16577650887) (lf 70927023743041)) (node (node (lf 25840603766799) (lf 105565196386356) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772813337) (lf 101165136543766) (lf 31339772813337) (lf 31339772813337)) (lf 1585337444088922204) (lf 3277107)) (node (node (lf 87421443301523) (lf 1835104) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 9076680890955053170744) (lf 4228243487) (lf 4228243487)) (lf 1621357445551800420) (lf 3449251)) (node (node (lf 125906229502117) (lf 11007123492) (lf 125906229502117) (lf 125906229502117)) (lf 15772262603) (lf 111830139851395719213236274) (lf 8855256894083166552088))) (node (node (node (lf 10134560903) (lf 6715425585324827770924) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475363537040) (lf 129751499767816) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 1843401) (lf 3285391)) (node (node (lf 149534722342924) (lf 8855337975369133785142) (lf 149534722342924) (lf 149534722342924)) (node (lf 12416622745) (lf 101166076067876) (lf 12416622745) (lf 12416622745)) (lf 1892581) (lf 3547567)) (node (node (lf 7896026205551489900678) (lf 16845438984) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11806492703664705601592) (lf 16040943787) (lf 6641530507245635469328)) (node (node (lf 1908903) (lf 16509788278) (lf 1908903) (lf 1908903)) (lf 8117504253868195217548) (lf 2023543) (lf 86871887822876))) (node (node (node (lf 9740205143287027277828) (lf 139649520484396) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64325255864341) (lf 81373390077966) (lf 64325255864341) (lf 64325255864341)) (lf 1826971) (lf 3277077)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 140749837434936) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 3490135)) (node (node (lf 253979) (lf 1130533258238197772) (lf 253979) (lf 253979)) (lf 1630279) (lf 1080994218401956012) (lf 98965710602256)) (node (node (lf 11745452171) (lf 138002669436984) (lf 11745452171) (lf 11745452171)) (lf 8855446076609772716176) (lf 140204310192311) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 94568603549726) (lf 2483101701) (lf 2483101701)) (node (lf 11142328842320922066958) (lf 138004682899566) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14832803989) (lf 2089087)) (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669463) (lf 130851816718356) (lf 135802102669463) (lf 135802102669463)) (lf 6510338135) (lf 3326245)) (node (node (lf 7822230220957885309074) (lf 1671244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 129757942218856) (lf 12685058221) (lf 12685058221)) (lf 6912794663) (lf 3285391)) (node (node (lf 999903581552459926) (lf 16845553686) (lf 999903581552459926) (lf 999903581552459926)) (lf 13490512009) (lf 70926084202601) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (node (lf 12953444497) (lf 6789077433839769534472) (lf 12953444497) (lf 12953444497)) (lf 135804116066455) (lf 17249067233)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (node (lf 1405158271937331224) (lf 127553416003606) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 193522637217886) (lf 3178809)) (node (node (lf 118208171548823) (lf 8855401042256591503444) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953575599) (lf 936857587298123844) (lf 12953575599) (lf 12953575599)) (lf 1621357445551784008) (lf 3359103)) (node (node (lf 1324114368627269638) (lf 16845832248) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 42336231399437) (lf 16577880243) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 9371756731943835041836) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 140746616209416) (lf 12282405043) (lf 12282405043)) (lf 1008923978503880856) (lf 3482023)) (node (node (lf 14026940559) (lf 116560447045686) (lf 14026940559) (lf 14026940559)) (node (lf 516157) (lf 107763280150566) (lf 516157) (lf 516157)) (lf 1990887) (lf 3211591)) (node (node (lf 31337759301641) (lf 1130512367248523272) (lf 31337759301641) (lf 31337759301641)) (lf 1153027620231151800) (lf 59930162339885) (lf 85771570872336)) (node (node (lf 1351817) (lf 1130537657895387172) (lf 1351817) (lf 1351817)) (lf 8707854109071898083468) (lf 13798732086116386390070) (lf 94568469331996))) (node (node (node (lf 9597722763) (lf 139649520484396) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 107761669537806) (lf 103916265447573) (lf 103916265447573)) (lf 2056395) (lf 3490073)) (node (node (lf 46731190542357) (lf 139650862661696) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466523) (lf 129755526299716) (lf 1466523) (lf 1466523)) (lf 15638241445) (lf 3318163)) (node (node (lf 1269899) (lf 138002669092878) (lf 1269899) (lf 1269899)) (lf 117661167575174) (lf 69826572574827) (lf 100065222246416)) (node (node (lf 59926403964965) (lf 1130537659237564472) (lf 59926403964965) (lf 59926403964965)) (lf 14430150867) (lf 2105591) (lf 116558702215196))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855392004271011168284) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11611234445) (lf 1130534361507938372) (lf 11611234445) (lf 11611234445)) (lf 16309182611) (lf 2007273)) (node (node (lf 1155085) (lf 100067235512366) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 135249460641806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510321741) (lf 3359007)) (node (node (lf 99516071190675) (lf 123158187999296) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150015983770) (lf 127556637229126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15369543845) (lf 3490145)) (node (node (lf 846763051944411276) (lf 1130493676355878932) (lf 846763051944411276) (lf 846763051944411276)) (lf 57729259987013) (lf 140203907735727) (lf 109960827043856))) (node (node (node (lf 2483200005) (lf 98966650126366) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 1130538761970434152) (lf 11745419407) (lf 11745419407)) (lf 1761367) (lf 9445881521099734106334)) (node (node (lf 7526974222789667537028) (lf 131953073193006) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 936856484565254164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523603999) (lf 3326247)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592311) (lf 135255903092846) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3309941)) (node (node (lf 1315106070263537668) (lf 138002669158422) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 13490495625) (lf 16175194321) (lf 94568200896536))) (node (node (node (lf 2617319431) (lf 116558836432926) (lf 2617319431) (lf 2617319431)) (node (lf 12953428113) (lf 9076473698983914684424) (lf 12953428113) (lf 12953428113)) (lf 15101255833) (lf 17248952513)) (node (node (lf 711647915559436422) (lf 131953475846196) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953526455) (lf 7305658333195195957270) (lf 12953526455) (lf 12953526455)) (lf 17248821457) (lf 3350935)) (node (node (lf 100615985488007) (lf 139652339056726) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325175) (lf 1062977069367787624) (lf 17114325175) (lf 17114325175)) (lf 16175145161) (lf 5756068777307456864272)) (node (node (lf 100617059360903) (lf 15570526312) (lf 100617059360903) (lf 100617059360903)) (lf 114912724082829) (lf 13724904574675183108148) (lf 139648178307096))) (node (node (node (lf 13745036271623) (lf 9371765739143089799212) (lf 13745036271623) (lf 13745036271623)) (node (lf 16308920467) (lf 936857583271591944) (lf 16308920467) (lf 16308920467)) (lf 1827037) (lf 3211529)) (node (node (lf 936828446616682632) (lf 8855401025763917086774) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558540946620442) (lf 107764488110136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 3391821)) (node (node (lf 101715094462613) (lf 1130537656016338952) (lf 101715094462613) (lf 101715094462613)) (lf 11953940565910847266820) (lf 132507057873069) (lf 86871082516496)) (node (node (lf 1908873) (lf 1130531060959739942) (lf 1908873) (lf 1908873)) (lf 132505178579089) (lf 16577880279) (lf 7527082315773431414812)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (node (lf 12684992653) (lf 1130531063107223622) (lf 12684992653) (lf 12684992653)) (lf 12544308438262509879364) (lf 1908921)) (node (node (lf 24740957888517) (lf 9371810776238875213870) (lf 24740957888517) (lf 24740957888517)) (node (lf 1499191) (lf 91269397528596) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3490079)) (node (node (lf 99516339658901) (lf 117661166649416) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 140750776959046) (lf 4362575901) (lf 4362575901)) (lf 7986815079) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 1130512368053829652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12101532526851584983048) (lf 1080995317913796782) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 100066161770526) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 1130538762373087342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16577650899) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1062963871201722388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967038111) (lf 3359023)) (node (node (lf 84023517546408279848181778) (lf 1753174) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4228309039) (lf 1062963872409681958) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 3277175)) (node (node (lf 12148056197) (lf 1130537656955863062) (lf 12148056197) (lf 12148056197)) (lf 8560226109437932765320) (lf 17248952529) (lf 98966247473176))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (node (lf 1974465) (lf 108860778528776) (lf 1974465) (lf 1974465)) (lf 15101239449) (lf 3219847)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 106115288703129) (lf 1044949472826425366) (lf 106115288703129) (lf 106115288703129)) (lf 942181) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 1130484879457419272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1581121) (lf 16040960235) (lf 5829873768000938803216)) (node (node (lf 11208532105) (lf 16846323828) (lf 11208532105) (lf 11208532105)) (lf 114912724033677) (lf 16443547829) (lf 6346391615862070296604))) (node (node (node (lf 9740205138888510980100) (lf 116559775957036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538930286629) (lf 129751768203276) (lf 33538930286629) (lf 33538930286629)) (lf 1827027) (lf 3457297)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 129754720993336) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 3473749)) (node (node (lf 12416393365) (lf 16845471756) (lf 12416393365) (lf 12416393365)) (lf 1026932878649892996) (lf 1080994218402152652) (lf 95667175669776)) (node (node (lf 11745468587) (lf 1130538757541249062) (lf 11745468587) (lf 11745468587)) (lf 1080978823225868432) (lf 17114783927) (lf 9371765730346996776988)))) (node (node (node (node (lf 1089541) (lf 7084324430306089467934) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1130538759688732742) (lf 61026049777679) (lf 61026049777679)) (lf 14295916693) (lf 2089211)) (node (node (lf 112710479093899) (lf 112161863598126) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 13959856148) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3227941)) (node (node (lf 117108525670533) (lf 131954818023496) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 16376266868) (lf 12953559221) (lf 12953559221)) (lf 7449927719) (lf 3342697)) (node (node (lf 10551960982613777399822) (lf 1130537656821645332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14027399367) (lf 1974385) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 109961766567966) (lf 11074117765) (lf 11074117765)) (node (lf 1581231) (lf 936830095480487944) (lf 1581231) (lf 1581231)) (lf 14430036119) (lf 70927023611969)) (node (node (lf 25840603750411) (lf 109963242962996) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558553) (lf 107762206408726) (lf 35737953558553) (lf 35737953558553)) (lf 193520556818524) (lf 3359031)) (node (node (lf 100615582834835) (lf 1966192) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341871) (lf 936857586492817464) (lf 8523341871) (lf 8523341871)) (lf 13282160193960349040712) (lf 3187075)) (node (node (lf 125906229436549) (lf 16845668388) (lf 125906229436549) (lf 125906229436549)) (lf 13758980235) (lf 16443662547) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 7084360466799689891884) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 130851011411976) (lf 3691421747) (lf 3691421747)) (lf 15101141145) (lf 3318163)) (node (node (lf 149534722326536) (lf 109963377180726) (lf 149534722326536) (lf 149534722326536)) (node (lf 1581241) (lf 108862657576996) (lf 1581241) (lf 1581241)) (lf 1925349) (lf 3195205)) (node (node (lf 1253401) (lf 1130494775062216712) (lf 1253401) (lf 1253401)) (lf 1441222253865320508) (lf 9224444023324234301610) (lf 7084252365015470014480)) (node (node (lf 12416508041) (lf 16846340214) (lf 12416508041) (lf 12416508041)) (lf 8707800064226900869260) (lf 69826975260759) (lf 6641602571436743295004))) (node (node (node (lf 84122371432581) (lf 116559775957036) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987297813) (lf 82472901722126) (lf 64324987297813) (lf 64324987297813)) (lf 1728715) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 108864805060676) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3539287)) (node (node (lf 1286299) (lf 1130538755796418572) (lf 1286299) (lf 1286299)) (lf 1468229558448218118) (lf 1067481769849749676) (lf 7822230214356251344912)) (node (node (lf 15772016811) (lf 1130531062167699512) (lf 15772016811) (lf 15772016811)) (lf 1728595) (lf 9372058511608756486326) (lf 7822338307344378200092)))) (node (node (node (node (lf 4630585349) (lf 95668115193886) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 138005085552756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16443416773) (lf 70927023792239)) (node (node (lf 95118293049477) (lf 1425454) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 135249863294996) (lf 100617327796375) (lf 100617327796375)) (lf 8523620447) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 139651667968076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 130857453863016) (lf 12685058205) (lf 12685058205)) (lf 16040927463) (lf 3457393)) (node (node (lf 999903581552459918) (lf 1130494776001740822) (lf 999903581552459918) (lf 999903581552459918)) (lf 128106595147913) (lf 70926084186217) (lf 6641539518842936737816))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (node (lf 16174817455) (lf 7305586267904576503816) (lf 16174817455) (lf 16174817455)) (lf 9076798001593970114710) (lf 17249067201)) (node (node (lf 96217938927759) (lf 131953475846196) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115288719541) (lf 129752439291926) (lf 106115288719541) (lf 106115288719541)) (lf 193522637217884) (lf 3211577)) (node (node (lf 100615582834823) (lf 117661971955796) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953575583) (lf 1044949475913433156) (lf 12953575583) (lf 12953575583)) (lf 16175145191) (lf 3383707)) (node (node (lf 1324114369164140550) (lf 13154607172) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 59928551661581) (lf 9224480056519836713138) (lf 8855337958876459368472))) (node (node (node (lf 11208417415) (lf 100067101294636) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 7305658325498614562824) (lf 12148170899) (lf 12148170899)) (lf 778333) (lf 3514795)) (node (node (lf 9731940489) (lf 131953610063926) (lf 9731940489) (lf 9731940489)) (node (lf 499763) (lf 108862791794726) (lf 499763) (lf 499763)) (lf 1990891) (lf 3293511)) (node (node (lf 31337759285257) (lf 138002669043720) (lf 31337759285257) (lf 31337759285257)) (lf 1613893) (lf 13429734148749317144652) (lf 9371648630159615164432)) (node (node (lf 1908901) (lf 1130504672680280102) (lf 1908901) (lf 1908901)) (lf 123709085556937) (lf 13798732086116386258998) (lf 95667980976156))) (node (node (node (lf 13624254603) (lf 98967723868206) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 108861181181966) (lf 103915996881045) (lf 103915996881045)) (lf 1663131) (lf 3375389)) (node (node (lf 46732801155093) (lf 8855392024062220468288) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056371) (lf 130855037943876) (lf 2056371) (lf 2056371)) (lf 15906676933) (lf 3375457)) (node (node (lf 1286173) (lf 1130531059349127182) (lf 1286173) (lf 1286173)) (lf 126457260597382) (lf 69826572574823) (lf 100065222246416)) (node (node (lf 59926403915789) (lf 1130538758749208632) (lf 59926403915789) (lf 59926403915789)) (lf 16309199059) (lf 17249001657) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p20484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178e2a7858e82cf059c5cd41f783ee0c1a2efc5e309a2177a608c51b052e06fa606c03d1819303e28e81be981b0e941b84c0b8dbe30040de4c09869a301e258819c980b1c5429c4bf797ee1a9a5f5c29104ea1af45f54c038012140c20f8370841f108408d4207841e081c18346dd8dae1b72600c6fd0d492ffe272853897fb2ed43874b8f80c62e3a5fdc503083e0e9a001c0450262000c0384bf9852e2faa5fbc6c70e2e14d25fac51908520de2334cbe300921c5403882ad8dfa19a2155c2ab05e60ab25f9c293037e2efc29d4bf18b1e165431d862a97df10dc1c04bed8012053a5e0c1bd178201c25f5c513009a06fa5f4c0eb02b60a440df81310d4619e638e8678851b01741bf4289851a0bac1444ba9916a0556185830d10b505460aa801102a129662f78ba8949328d452c827714912f9e19584a115bd15e6009809716d115d62bc84d70ae91aae39086aa97cb06240768b688d5b1b543564be38a2214e210fc1ed043d2f8628381b888331064240419f85de0ba4255819e97bf0d141a481ca97bb0d0c1524bdb81da053a5eccbcf0a712f5e01181ff03492f56076811e97a701f40644bd180fa02a22dec5bd04d12dce0bc8b7309011d060858bd08a5b14b40e546c585ce1b54362473585321d0435cc7350d712f4624c835a979f1c3c5da8376831b05dc0c643ff87fe16fa392c7390e4907c60f88014979b0a4c0df4bcb8a3a0dda5e4c05106f12f1e12e8306978b00f408d4bc38a5213825e0c70d0cc910c607a843108111a5634a87390ccd2efe386870e977b004400980c6977727f413889968ddb1cd437643a7874e2ee60198370976f138430c85bb09010d4e1948352976b1cdc36d4bb380aa01ea5d7c619175d2ec62c781ef060d2ebe2db8480975b09c42758027034d1af615d869f0e6e1af25d5c0ed023502b6258834d0c5902ae055800b01592d961a28b64973f185c25685f50c552e1e0ba8331024a0652571c3410c2e179431f862a95bf12ec56bc357150b1c1c38486d0833b05e40ce4949895225224a5c4850969252630b8643120f0d043164193894a05d409381930cb710ac32d868a8243241c4a486351295047608e800d024129ee01e836c8d83154c1dc467b80fe0f1c054429b80c20a6a32ac6170bca18ac23785be8c9f12ec31185b98e7a1bfa291c7350cf50a6e21e8b86819b0d2c317406989f60daa020c045008e012402180cf00d2019c29180cd160a29fc55c8adf044e0104285829a857b13ac0d2429b83aa2c1c00081cd03a22b5c57484eb0535010602081d5160e00040e881cb15d207341518ad7161a13ac287829b8a721c44389864f0caa1a5436081a5057a07ec0ff834f161216a412a40cd819e0114023804300820a6c4cd8a771566089c29780cd07062e14257834503390a6e06780470086010414d8b9f15022b845d585b914f608ac57145b98452089c542429b80d2011c021804100022e7c5408ae1044e07545c28b11053607342868aeb15b213ac2dc853915f21c443278695034e09ac1388273152e2c5c076803d084a05a408f4bab970a14bc066814b07052ea61a386288b3b14342ce853a974f09941834ba58a420e025d1c25d054d2e8601e811e8d7f2dfc35f4b9d8e6e1c3a5cdc0ed02a518be30b862e95bb1c743604523808a011c0218041051e148c5ce8a771566089c5c24523851e01a40238049008601040008b0514fe2b7c11381cb09aa136c28585290a4607345858b0715ae13ac2dc853915ba1c443278695034a07ec0ff8b9b16112e7e020869c973b2e7402380410d3a2b825cec28f008601045c28b9d044e2a025cec52f00820e5c1bf4b9b879a16a42b94b99879a2e5e2d483ee8e4f2e5c29c46578cae1c9a5cbcb7f0e212e56283803f06dd2e2e37e86d896ff1ce434a469d886e0e5c1be469187321966290837e8b731434274800116fe14e40468717034a196434e408582fa021213dc27b0a0a16e42e946618d2212ec330870a8d0f2e2c3434b938a9e16325c8c617039614a4296862e971f14bc1bf4add95ee2e1456e4b8d8642062a5c5c73f0dfd2e2608b810b0029062e24c818a970f14ac1c14b8382ee2e0a5c2c52f03952dfe2868b7e970305dc5c046758e3a19d238dc72d0e351b5e39c86d68de31cfc37846f58ce21c02354c73b0d511bce38486f48cb7196c3794b8389362e0618d818c969f126c5a746298c2e18a25bfc00109d20d9429c8b7d8dae1ce4388471f89ba137c2c6465d8cba1c7a16fc2df05312dee050818c96f30edc2404b7780b2031a331c6630d6e0a625b3c32716cd1a0636586718e761a0232fc6d101aa197c3384b758186067a5b9c0f503392dc61fc842a96df09745b6c1ef063a0c1a5b5c31f021e0d6a5b4c18d03120c7c08f4b6784ae0a625b2c179027606723a2c50306e11c3639b869e8b272d441ac45918b22136c2c940cb8196003c06646d38e8a0d4c326c6610da5134e326870d09a51abe39f86ae96c703b400a4b6182f2067a5afc1af03d12d763648b5b8e7e1a1a5acc7430d1f1c24347473d8e7e1cf25abc2eb054d2d56269870f0e6e1c325a9c35716a31cf439f86c8969f05dc05183210319062e0bb811103150d6e0bb818a86b30d6c16e8358969b05cc244830f030512fe0ba84a10656065225ec3b507a5117e25f845f09792d2e15b832706b1) (ReplayFast.packedGroup 6 0xc5c167835c99bf308439782a699bb160466dc339094e188a66cc10f030d335e0788cd58b761022606c6431819334e19e82d185a20d72668c5ef0c551ace34786b2999f191c164464187c6124c3204ccd86360d72665c09d170533260f68202998f18ec2c38a588acf15ac2b384e0998b0cb43104cc38de610aa660c1ab050532fe2c08622997b13fc1b84cbb83860a9265cc49506b5100620080f6996f06ac1424cb58136061a089c113050d31762928c5c85930cec164835c99530d246544cb38a560dea658c0fb030532be08c835a995b12546234cab8bb21882654c0bf16cd1bce3798742994f0ee42404ca581360632651c1230baa0aa2650c49517012f3624a818c958f01841be4a5f811a02d40cb80d50d1b19bc3464a3f958e28fc028804f147528fe5638a5f009a28fa563c045008e0124563439f873e2f3233acc7504e619d25b1c05916c5327e28e81bc81df03bc134404180e201040004c9d895218aa64dc05d1739312e2068c4a9933007c3344c978a0e0e846204c958a2614e2649c42706f5306626e8c189903141c64043dd89ea0f72648c4af16c1323e01c836c8e2f0e4c38b4c8d89ce322e00d815f0cd10dce283803f06e532262aa81f8990f007c0384c85890203c42044c278032010c6134c83886e0e4c3974c81807e0dc25becb7d06c931fe219842d0901040e08181a6980b0ab46024c7d82b201c263dc42114f531e627d83a31881109601e8424988300e46204c7584e631d263bc4f506c90e66290839898eb13cc0d34557876a155a35fc25d055119d635f82ba820719d40814c738a2e06f21ccc399051931c606e80c8976705ac5d946df809a1b7a5ecc0510a2613a41c38bd898db00ac1c38c6d034d31a6634871098df09741a182a898db2dfc3888be298d72eb4275872698d32dfc0d3469987760fba33ac6750d3130e61488c38989f043c36dc31f09360d6a1eec02b06ce069c20586da87af0f5c23583dc98031c346008bd70026313a600c51d00a21c3460081bc98cf03b461d8bda98cb0d14154441d8a222f3a20bc41d082d194e25c86530e01318e0768ba098c309741414c5f868e0c1a62ec71f0bed316e3388b4c98b30bb40c64551809a154262bc70f176a2f2a62ac34d18a712c45b04c5189d214e2627c28f02a531362738538989713c41b34c4982520de238bc42106e119b63368716988f0c6c1ad4c45867e06625cdc2911735310e12f80f6985b226c0968882982f098c07b46dd8936062229ec6dd06f114ee29e84cb0a752fce255819a884b10943a24be580ae0df25e6c0571749068625881a097830edc0424b9b97962e6c5eb4b7b8a8a180430385bf09c12dd6049801496d30d145b3c4ab16c11cfe24a831f03191cee24a81888e7312a431e849309911cbe29783808e5b144c5f94723808e2f02334c38b0cd11c860bb8be48e3b05dc5b445158a2630b2112c51504491af602386bc8bc30a4c2f04709808e1ce2383c05117991bee0288c16830705cc0c1419782ea065a37cc49b16f506160b98184830305cc0c046e785662d9a0cac17503291b561a48b748c4b184c31246218c261882311c6130c451aee36a86ba8ce71b5433946c78e121c1a33ec7090cf919b6363866c8dc71c84371466f8e4219ba329c73b0ca51b9639d86e688cb1cfc23246b78e7e1ada12dc71d04b51ad638e872e87671cb41d945b58e4616d2232c6f908c9194e37d846487671b941d9425b8d6a096a003c653000d194632880069827137c2b84c0f82ee304a5ebc051181d0ffe30c83fe89df13bc5eb4bcb80a22f2a483c617120d1a76030869c81ef05ec07b45bf8c3216fa313c6170c4d18ae30b862a8c5b185c316418782ee061a0c4c1770311063e0bb818e8aaf186c2ab419b82f2066a0d0c179034106660bc8198984314ac6104b9f868e2e7a056c61701592e160318b8498830f3c1b74c3f85f60bd41534c3d826a005261dc0bb002930e62748c378a262efc0df4c35884e0df2619c01301492e76293837e8d3f144434f8b9d17c52dbe1a18b6e8db709ac08f46a78d8e1a9a34fc69f0db606fc1bc828f084e054a618c3b707b130be0a980130191033625680cc8107020c064454f8a4a153c270464f893e193a616c075177f2efc29c4c2b89d214445ec4579893615e2207c40f0e021bae39d86ea98531a041a84c0b975e1204211c0f50811106621184188aa3144c36f42098aa20822112c225042e302a613c0d100dd309602f82a30a59308e03f8480873701841cd4417882e1202610c061087a0e025f4c04d17d11786023851b0bc11ce60af82750d791c6639c8718983f187c46145c789e210342e346bd85261af403a46c389f61b0a394c6a70b8e1b1c39446418c82303625484c88d87108460642e78e7e1b0c1734c1d8a8a138260dc5550b1d306626f858e982f0a4460746fd82da00bc03d45e180ea16cc2f086fd0d4d30562f982aa982712640c4473789ae163a33bc7370ced1b7e14881be8db31b7c36c85e08cd70124335807097df03ac098439b8a420e6c5f74c01842603225e6c29717ea303c5cdcc010dbd0f461e883c90901089628a837684130894104808103f11cc62f284e08dfb1b1c39946d98dfa1cc232bc6570db115ce02380758a362f32039c54f0ae50006039800100e91b8600f83668cd719ac36386e11795)) (q (ReplayFast.packedGroup 6 0xa226ecc34d1b2d322600480c88103020464446ab89360c7c3554da1863e04546d04dd7861a0d5a6eac68b1ba7148c0b04d87995e0c7c0bb849b189e1be42bc8d871a2137462e080f90825369e1a28da69947129c19c8b5b0e7a328a668c34719a1373e1418505050d35ce030815299770d1465d468d84ba35ca0fcc1f9060d034e34680d29b670d046d94dcd868218fc6704dcb867e2d826d4c73d1b51155e2c185569b931a041aa4dc787f2196e252865a9b8712346e14dc5891a0c3c6e1c0fd0305179e19f835c880711c404a808484c3100c2f385cb04c137062ec8129148d36fe1c38a669b7b09741524dbb833a01645b04bd397a606626dcc02d00f535be24c8d6e9b6f03e414140c5801603126dac05317a536ce31f835c96b3129419c8cab025a2d6213cc279060d06ce18e81b3022a0a0a6d8c25d0bde0a9a6d7c05502a536b61a0835c9977051c65d4dab8bde35126d4c4a3197d369e2f9814b05510a6609282988acb09746ba8b6f0c3215926d2c327056e0d525c8c2b705a62bd22b1c4b1069a2e4212fc25f050915862fa862e899b158c26685608acb09745b783430c3607222abc5650aad368e2e781b1051134f605685831a7936860d782829b3f0bd41084d9d861e35025accb590329328e3108ca30329366e2c380ac9b33120c5b54d898c3607cc1834d75863a06d42e78284987b04e461e4b3f814636220cbc63b14b1030e19a81968183030c06046ab822a2cfa342c0b5066a35d22b6c6ab0d090f861f0856d0b61365e5b0807d1b0115ae18e856b036a08426c5c4b116c92f0e0848115002919561a3825d0a8e18ec32a8a590bde362c2c18bc3054d3656340835698a72d741ab43b7876e36025c8cb9100b6314a39bc4d50e6d30be6a285ef185d364e17d82ed050903060608014820f041c00a4b73833a2dcc0a94d9184ba3642130c2610b7d195e32b8c4a9b230704153467d8cfa1b4232ac2610b9619526c7c1ab051103362f680cc9b1b097c00a4d8b8b9e18426c4c49b031d361e084801483f30ed41db81f89b0b06341ad803517a1360e34083589adb35b4145446588ca2e1a6c0c19d16c201640644d7f96ba0d42617c4b1069a35140ce8b610bda01646174d7d8026054a6bdc3f1163535e6258834d0c5d162e2c584e09ac712646b14d7783e6155a6bac4a5032d35ce1a28306995f0c7c6574d71825a12940ca4d6f863a0464051818e839313842f881c9054d35b617d82108be317a42f884e098cb09746324d11863e0d6a52fc33514bd193e309864e8047008c6884c6d89ea31b2615c387185515e600585789a4b17446924cbf866e32fa69ac49d16e134762738d1c996f13cc69a437780920dda658c3131961010600c80408c2b0c7465b45b58c2a16d25f5c15b17d535ae18a848e8c43129c3104cab866632aa63bc02b18ed327e0288c9e9a3f018468f4c4b8052312a652c321194932be24c8cae8e2f00f438b4c8380c2320a5fac04f17e935a619f8b668df305dc37c46d582f21b525f0c31b03151cbe031872e920f00fc5f0454f8682241c2a7862a9acf0cfc67c4d09890e12ea247c48f1a1135962478c291a11358e1ad818d00fa2e2208bc117031d349612e81191a49188619c862097bb07045ee4cab894632aa6b0c4a9068e18aa6afc30d06a115762ad855c94d312345344d41891e35026aec6371ab7127c25c4d59813633626abc125097d35562f782a89aa712746a8c4890971353e2c38d4d8c7602b232dc65b0329352e25281270329352616f83509a8f12e42dc86209a8b12c41a6862a8a5b016c2964419807a106465e4d43893606326a0c08b030934fe1a585870c511cc62f587309a7b0d3425880ad0c5616143984d3b821207c20d0c34d034119a600e84eb0cd10f7636b8b7f07b90d9e01584f506cd34e602a80ed02ca054a69bc5270b1934d613b81a69a4713fc6914d3383b60a1a3aac291186d08960288224834b00ac27a81a48e8f1d1c3a480fd0ea91d1e08080ff0e8d19de3498677026134c627483649a330e4468c43cd87220f345ca4d2f858a0b540a8420f807a083a32bc6570b8d30b610b8c2d103d34b6292858e820713cc13b81028d2b1a545d6437787120dda695c22b0195115e22b844706f534a6253819688cb2d741aa420f82f605dc10743bd877a1192693c17b02fa00cc00a4d25858a0a1a5aac03b16a9348627f8d209a470e841e6841f06d534861e680729a3313fc68c4d1f82f605e421b814e9a3b143c29c4d1b89fe0e8468cc3cd06dd345e2cc85349a2334442774d15872e2e72689c3bf071a0d92688c69b055a0102687c4a104092fbe022815917dd343619583549a1705ec0be80149a1302440c24d078d721b32682c61b0aa61202681c489196105260a1814900292d561408cee8abb15742ac8b549a030d14257814b033933fe2448a6899fb0d1409d819899f712bc09e819a99f312bc09e819c99ef0d140a3819899eb12245348cf38dea12ea678c45f01aa2d0e339870a967f02840c742058cc2065a100c20505c20802534c315011206122d2cb3f14d20e245a140738b4a01ca5aacb550a6d10be217848088270fe42094cef8a0a06e2676c34b19d717b4256862a99b30c7c66c4ce983820aaa316c5870c59339e254863d0c5b0d2c3164ce5892a2daa671c09d0311333616c8ccc99c3) (q (ReplayFast.packedGroup 6 0x16744f38957133e278c4f7838b135e0ab438a8c4d0bf627b24d7c15d071601040388971003e278464b89e48b3b142c0ee8a3f03be16742928a2712d226c450b838b0aa20574352870d055a1c3c4bbc04100e231344bb801b1462082c5aa89988b3b142c0ee8a3f03be0bfc17c82a50a6216741488951135226941c5841d135d26060af84211301235e1c281dd12c225441c38be912b6253c391c4211901167628581bf0e1a1c3c3518add0d421c6426a81df03ba186c2ce89af11ae084c118823b0ae21c8c5cd896112ca258c4d9c4e51a2d1c8e28581dd0e4625845ff89628e471354285815d0e4626cc15d459d89aa142c0ee8a0f134a2574509815d057609ac511859d189a28642fc8a14944725741c2838d141a280401f89071a360dbc0fd8a11077613362cc84cc91af142c0df870d0e1e1a9415686a315ba13540ef81dd135e235c2cb824514462e6c4b08e870a6a256c4af84e5007e346c4b14b9b83ba05741c582bb1d1609ac4834a2383ba14ec4b0815d057601c44d9c26b002e06e24d7c951135226b41c5859d189a26cc2fc89ae91af235c1c28b9a91af221c74e896514460e2c46b4e9d8c2e23bc74dc58111d53a664b48a170712282274bc95713c60e244f04e9593be26844f9870713fd3a4e4cc8beb146122ae749899f13c626244f68295085209d44554e9385263a4c4d78981134a139c13a85b30e522f5a749ce93085228545f5898e9d270a4c47447178a0e1c5a21ec52b087a17da748c437158d3a3e30d86190a0e1382746c5110a26278a745ca0f140a0e244b043df99020f7c1b94e89898a31fa662c63719893a1e274838717c5195e13a86569d0b18dc6ae8a851bdd3a0e07e8d5f1b853a062c0864e9ba70d046e944f389560cfc0ce41a9804e13cc0d44b6d863a2db46c4858e9cff0bf417b82a49cfb186430d84e087af02741eb4e7b80a601ea73cc01d00dd2f2628e8bc896772b6459d8e7784ee2a8a73acd95169937ee6fd83509bd700446f54e73862e39441ae4e718dea12da737c1251cdb0cc433043ff84ae0ffa735c5a10cba1c12734c52106f5399e2dc845e9ccb12243ac4e5b866e351a6d8c2c51b61195616286548af305dc2bc4d25861e396a2f3c31b0bcd340e18f8d24996f009c65b42678626340a099c2670265398e00e8ad88d3f014434f4c0180b23002633c05918cd2dee2a08b7a9acb0c546b24cdf80c2337a440c333110139861968329064e222272fc3150309397617482a89cb70c54435484d893e128424e884c9cb3107c1434e1d816a387272bc32b1a95395602f8bda818702d406140a5801e002405245098b9e14226b6cd6d06d914260da85089ca7127c56f4e1f9c3e1d0a728c2f305d20a12727c45f150a0d62726c3bf14d9392e078811a8d1b05e434648f1890e12144784e49809230aa01bc03717a138f671e836c9c8f13ec1b84e45890a2402721c30d103939060d7803d051138fe5ae8dd69adb00fc6b64d47893e351a71ec31f022a00e40c34e3b863e36345e182869c73048c33047cf81161f3a71bc32b06ad38d624484870ff538ce24387889c6335e41a68c21033938be24484851011041e01a810689ff13fc1b54e2d861e0c343ee4e2b950229b40688a509c531a1c0ca4661894219840ca47d1811a02243e84c5f8c2e097462f4e27809a1d526b6c31d007200f46b64e2589ba10226dec05900b636f2711c487107523ce24388f29c430c7c0bb8d8d060d387e36384ba9a8702746a14e1d866a343a70dc3291bae207270cc487090a24826bec46901ed0816250832b040917360078d7c8b9317242e64e179ad61a046eb448f8122156c2474e15827e071c1554e138222063a14cc331053136b618d8dac818b014c062807a9c2301640a743d3920e06e428083d29c1f0c6c1a08e049b470b4c6d146e7813e04340c3429d864e1b9a0b3cd450636179c1a684b1033a0a746dd8c55015a05dc30b8e0f060e0204103818719d6059a644c00b1911383e07985bc9c1b126c0868e0c8da71b4c65541138ba2044a016c02d02e12cfe1908b3e822f1264190809f022d04be199812e9c1b02840c44bb79bd236e235cc52b176d0ede23883b685331a2c35c8257056a0a62705c3ad0df938262c8853087eb11241fa4e0786360cfc702c2d706b9360e15c8d831961380e1598d7e9c030ed469646e785661b9a6ffc01300220322317c5ef0c5d37f61da84808c4b3414696440784ca0a9a099c4070b7d04be2518624800b04cc002812e9bf71a046f84df98572372465843ff82520ffa6fbc2630551332609381608cbf197c1ac456d85960a9a2b0c3470ac1123e664856d091d37d65ae8d709be70d1c2f78dd38c7e18aa6afcdd30d05341e31d8daa8e6b08ac12a422d864e357a040c22d0101086e0dd821a87ff0ccc2ec87351955088e13285c907fd08861118c3e843b0884172821c8dcf1b9c68383509be30c4c2468101030537be19383549ae30cc46b84ded8ce2060a699c053019117362e684e08b1734cc14545898b12162a6f5c009023537a600780090151129e2538339032934a619c8d289bcf315411580ac9bcb08ec3254de380be08ba5e0c1f5012e2f026f0c1e1051106de08a81b70511377e28085708c4b176431245cb84ba173c2e581c883ef186c0fb4ddd89b615c26edc1470282005201bc035006e) (ReplayFast.packedGroup 6 0x149421c85fb1d1e142c17882ff0322162c4838245041a082c12181ad003206e40ab804083730e2c33540198032006c4b641ad945a32344ca4041871608940d68c4d0e1e1c5460082ad12f225ac0af8040835b287c4cb8a2b0742057c2cc87be83230e2c0768169084232041d08a1d143e0894273897d00b21a7a03ac03f00a20e2c1ba8e8f0a1614cc4de853100ea06445188c571899064620f8c810742288203ac38b0092185c28a872d09ca139c2cb86fb0b2228ac118890716aa09ac4c9815f0d79014601f81dd137a255c028841f03223202028c0511d1e077417882ff12ce139c0c88c81081610844a7858b04ea241c12281ad12d201d42d98728835b14944b28963118d06461d0895e807f3a3c28381dd137a186c23e830508e60be423682ff007e255c4ae86b90a4e0a9c4b489650526258c0ee82f105fe1c5c1c9894f1902107c4b3858b04ea241c12288ac807f00fc0c88a110df616a45064191807e26f4239850708da186c23e83050d720bc417f87170726320420f858b120e08344f48191164900fe00181ad00c200fa0d6c4e5137a06b4747850b13c606e450b82bb0e221c647478525142615342af83bb172a11441b942bb9d1e142c27281b9142e14944d98a1283732fdc2b941ad9d1e165c37d81ad13c6284402384e50b32284c2928a170a2a0e146408421083e263c3848a14835b3a3c283861b08fa0c14239846d0d72149c0d68a2f0b322c920d6ce8f0a4e06b451489eb09ca011c28a838519021c5c20f89950e1228b20d6c35f0b320f3450d839119021c5c20f819193261c24515403f886e0e4c1be400383ba186417c861705fe0a940ef800312b2277c4fb89a10a2606444ff81ad007e27c462881b90b3a27ca0dcc513008e1c3c38a870d176a0ab45eb837902521d5201fc1dd12b2077c4fb81ad008e186c23e830508e611b428386b913e61074747852513f600fc0ee895903be27dc0d681b90bf627f20dcc51309ce14dc4fa85991a3627e20d6c38d071627c44f9852b1d1d06460ee800312b2277c02389a103be27dc17882ff17f21a9438682ad0e1e06440d68385071a0e2c4f889f30e2e241c72c8c80835b34744fe8b551316006c63e419183be000c4fb89df13422fe4386870f0a2607744ac8245041a27e40c8838b13e622ac4d989fa832313944ef89a117f21c3438785d50a263a5429b88ab0b3227ea00bc01909ca344a002c3bf06c9000e0ef81dd0c36186400185d50a02005c4f389a9008e0a4c28d857302ba1a8c3528679055a0644502801f00e20e1474586bd04d60aec0dc81ad000a13820dcccef0372289426a8c930bc10aee004803b132230d45f4419183be279c2b986a5055a1a8c33c815d052617547478005120e09ac35e400583be279c0238617048a082c118824312e60064020806d070a03444bf8e09019601740c8837d084e001200bc0030a020bfc17c82a5002e0aec37d84cf133e27a414a815d09ca166446a87b5070a0e344f084531901133e15d850f0a0215cc386870f13661bec4e642bb8a1e14042cb8245057614ec29a8385071a0e2c26784e5079a0a4c2b986a30d6a177430f84e3140616bc50544e39902241c13586bd02ba26021e6c9e513c2278c1e689e885771c3c38987150e1a2b741568573133e011414a815d05761d54135890713c1005e001850105fe0be41528017048a138c4f585a713c9138e00b88d70a1e011c2b9872d0e1a0e141c6838b0e1e14d4271870704d61af40ae89ad0b4e269a383c61b0c321c1c48384e10a4e281a00bc8d70df6254427289ab002e27a24a8c50f0a6a1c3c38688d50ae625844f548d591aa011c28a48d5933e0a540ae88d508b61ed246bc50f0b2e1bec46b89e9133e27ac27289610a721c3c5da8bf512a125861c589519156278a46bc5970df6143c02380750e1a1c3c00b89ad13562ffc1c588ab13491bee30d86fa802f011c03a870d0e1e1a94156850f02ba1af413588d70a2a01c40208bff09c6005c0dc820d041625d246bc15d0d7a09ac02380750d4a0ab43aa838507161c1c4558a0719021c5c20f899517d628b2455c61b0c2e34da383c5d508e611e421f8a011902102c210841f115514060ef81dd12c2255c4a885130a02268c4b189650a4e2574383842911ad268e5fc870d0e1e013428981dd0e5a14d41c284e909ce256c4b38977883e32024b1c61b0b2e16644b186fb841a377a280cbf90e1a1c3c28981dd0c36186430b8e8f12b613a429a859709c214044b185990b1a2592001c1df05fe0be415281dd0c32185c00186fb0b3a25a237dc6190c2e1bec4f7859d8a56167237dc0470df6142c2958a27136215440ae86a50e1a0ab43878755141225dc1c28c810842107c7494755871a321a37dc0470c36186430b8e8f09c2138c37d89a30b3a1d544d849a38c32185c4d146fb8c32185c37d89a38b3a289a37dc6190c2e0e34504859d886a17da001c1df05fe0be415281dd0c32185c2ce8e8f00063a6474b8e8b0bee3a3421386fb07160e3450046fb83ba235c4ae4003947e1bec001896112ae30e44ad40038df6000c4d746fb8c32185c4d489b1134a268c74685f7084e0de45fe8e8680070a440ae80030df6154450740038c32185c35186a50cf20ab40018071084e007c2fb8a08935f279c4cf89e313c205742748c988b3b077451f81df0a16)))) (q (q (ReplayFast.packedGroup 6 0x18fc6754969980e25a462a45078a0e12e24cbc32b1c0635c22c9c59319b926561878e7493270cb431b8e52931710246534989882a10c24c3c6710e02354a108c5a904210a2e1458609050526061608d9092ff12ac0ce497d861e37246e24623893e188a4bdc4a10185257e252812712bd25e61898df8854b0ba415244f189e22904564815f151913c62788a3702ba2a8a278c15b02b2298214ac29509e1029e0078009014d25d612e82c3050d25ce1948e1692e30cac62980c291db0d245b34885865a0ca4476858b110925b6093866092d70d2405f81988d0312a4340496981762d8a4adc31b092a2f344ad835a92cf12744a540138026004471d4965891235724b1cdaf001a2eca4adc4f311a635a2044c30f0112365472f46438c6e1ed2315c63712b510e62548643068218aa0c8c30f087206420b1c1630cfa0d524b0c4ab0da9257e195895d9baa06524adc32d1a8d25660938dc6843b1acc10e479f84e21e7a4abcb6112a30ba40c641c989b60b1412e84dd09aa07224a7c5ef1ac1235e02e837c916f124c1f284c88db3128471484b68b8718e433044f197ea10a436c41bf89e206940d385c30ab901c6289804709d6007445b81bf11ae01c415a8c691929235e2758c04916f144c2758bbe91230dfc26d83b88f6312b42f686268f5703b40b484371ae601845ed8345190600ec334c2c5174500ee210816918c500962108ba08033224400c89d90c0a000417f82f1050a0be42fe82a7137226dc4de89d711ae0a4c45740199122006401289d90c0a000417f82f105061ec445b401993b2224400082f105fe074c00c8605050900664ec88910f56006401d8605171e00044e289b71382235c636403b971e0be417f803d08420dc426a803b1742004407681cb0bfa0aa201dc00102ae27144db866912a900963d58b8f03a600ea00cc1d308e627643d58b8f044e0be430b81c1122a131c2228b6100320092496c03306d9245611b8de487bb03b40b2802f07b924461598dee91af235c4de490f9176216c2ad88c68f57272430dc6190c361eaa46bc273139d1ec600087b113b6277413a89868f632eec139827713151eae2a08c1c8f3f056c3d5879f025a1ec246ac0471cf1063e03d802f031d234e03e803516c5224630689d88aef24c444d8581125900fe01f889081c303846dc42fb857215da0c0c0fd03010bb617d82ed050522b604c8b7491572ad45258159152120de0068bec8f7f316c38047b586160ae41aa47558be615ca396ce1f197d1ca6254862683230c3c0c8471994a22bac0af8a968e2f11b423984c88e1318cc37646a586761a92383c2bf17451bee24f8cbe8ddb0cdc74046e195ca2c9c10b8a868d7b2d0c25b46b9862a370a352c2bf0d7d18a61a08628860b0c142b7469f8c8a132234ec34503391a1e6bf8e568d070dd4133420b817e082a340c63d099119ae1958dd68caf0ca41ab45e195f23934589459d9cd6117a2ccc6330672193a247c315091d162e05f8c548a03122428045779cae2d746864573859633a22b8c30f1d05157e230865a8a9b122429ec30f17cd14ee16b863f1b5914de7388df08a370d0428d4535815a17f46bc45318716298a292c60b0c02351228dc63f1999145623a8b6e8a1713f472b4507950a0d52282c34d19d5140625b86f504cd13f634384b689db0d1409d86be89cb0fc4589441d862e1072271c34d19f1134624d8ce2899f09741a38d54887b0e2452944398d02060a20ec25d057e0a1a1e6c25d057e0cec1524379867e0b421bbc2d31b1d0dd637a845e86e7169c0564369868e36c21b2c5d506bf127c6624305969e15c215dc33f19210a061a48cf8844b119c1ad420d8a7a34c2105c34916c106e61c68dbe835f0d240ce41ad8d061bb42084191865a0d52068c40d06d101b6068806c80eb1c345da8c49037d0016276800480a3187c49c4025921e24544698b59106d0016012800480831c3c5da851106ed006e024801b02be01c201fc9150b02244201dc9c50716255200cc95f0716283200bc0631a29000e022815d0ea900060e681db000600044e4400389fa150473e40018006077400c800112ae256c5ec895d03ba1a744af4001803200040248c2b1381000600c80030002280434e8a02800326f400184e9071a000400b803b0dae1c4429c8c951d1a0a6c4f7403b800626f40008017071a13a4370840b007e0ab438a8539192a13444f6803b0cae262201fc003137a000400b838d008200fc02889ed18962622028c38d09d2186430b8047186e1d54147815f087a263a020c4e9071a1b842058003137a000400b80ed0076011c61b8755051e055c4e284371ae500ee076803b0c3611f4182847308da278c4f78c210d72116c0d8811e802f0e3427482f905fe175428782a70a721c4438786d70e1a15cc4f189ed00c2312c4c4843701da05a40a94001871a13a400f861b0c321414020850f0a721c4438787150dae1c3415686e106ca15cc20583bb0ba606bc0d582810aee26244f4815f002e01c400089710086033c5e8897a808314141c684e90c3611f430c830508e611b402084e10d72142c29c87110e2a1b5c15686e1007e102c14085d2808317ec50b403f93de2664023815f0ea9006601f80510716012400c804113da107c64083a113c90106747850b179e313200cc051007e3a3c4de800300ea) (q (ReplayFast.packedGroup 6 0x169c5c78020808f274c4eb805d00fa0df41f688911d11001600d8b21002e2c040118a5b003e1c4436b8d3107761c541568041161a00146138b2516322a1c146852f15ca011c03780cf172d010600b8b010046296c00d8e491641000e579802314b6005c580801b1642016438a82ad00062b0c0208e911619016600b8b0100362c842748be30a722c34027c01b1642144c02c402b808e01b2011c01b164200ac586851100462b9400b8b01039e075c56d8af3009e3a1c63583dc809f2b0c027806380362c8400b8c2b160100ae02c80238046009e0ee8ada8047006c59080270e22008a013c017160200ac00d8b210dae2dfc69882bd077607ec01380630aea2c92031c02700362c8400b8b0109d200ac5bf81a7057a1b5c1b38d310a2601942ae83bf0ab606fc58c83fb04b216d4072867301ae1e12013c01b1642005c580802b16fe0af427481a70dae0d9c698851300ca009c592855d077e06fc58c83fb04b216d4072867301ae1e1a013c5a91631008e00b8b0109d2325200ec16b12c5006e00d81e714b5006e00d81e515e5006e1ca81d515ca011c00b8b01003e13d400d801d0cce199436b8b7f176a06940d38c7504da09bc58c8023073226ca011cb2b09f207ec00b8b0118ee0eec1b38bb50e1a075457284f513a22754543802100e62c9400281fd0ab229c40718de90d222c3428e8c9f1792134c10a83f90d8a16d2010cae5164e1b84639401d83aa2b9402380171602006c00f806f019e2c6400b8b010b5a0eac4d7869b17161a6463b401b83aa2b9400b8b01003e0e24586839b1586181c0ae82910cea2caa00bc01b002e1b0c59040178702006c01e84251656139c0108023004e296c0388adb003a31d45bf871100ea32f459289a7164e005c5f18b0d00c62e7200bc38b161a005c58c40758842006a038c7230035009e0e9802380361094595802109ce2b942108c8115b6009c71380711586296c0b28022804f006c2108c8115b62b9401084251656009c52d838b003a2c3463a87ab0d262b0c3868550804f2b9400d8421004205b40118ac30aa21a845bf8026804700f4076805500460052013c01b0842320456d803d197a2c9453d84ef03a229c2010c01b00421c8c56d402195e600840364023807a29ec2bc8baa80432bcc0f18a5b008e144c013801b007a274c4eb816f084229ec65e8b25163200841e783c3079603c40768a7113562b0c2778023161a01d434940278036274c4eb81e314b60e2c5868b1902de10840108a7b01e20f0c1e589aa804300f4210802514f6046c13e83cf0796063200dc027161a0e040758ac3037a0324579802116422a7c00d8b2b19162fac0818a5a80370e040138b0d01922bcc0108b21153e2fec20f8a5b19020e2c00d869515b503ae07581bd80422c8427584e715b625dc59540eb81922bcc0108b21153e009c5868c8b14b600cc075402781922bcc0108b21153e0e4c0138adb039a3204572841f16562fac0d1ce911585009e1c980c915e600845908a9f004e296c0198bfb165603ac5618beb0207074c57240eb9766039458c402781d6032457980211642040c572802700e1040e1c98b8e81d70324579802116422a7c28885130a1a2c345728b2707260734641872f03a608a456d8ac3084e296c5c28bad008a0564075828f0ced03260108b21020601b454f81db15b6068c0f18a5b008e07fc0058009007229c43048b2b196e1a4c34d870d055a06f446a8c270426033c0648a8683ff076c56d81a303fe2cac281841f06e20e061d08b1883ff008459084eb153e1c9c65b41d1879e2c620d1c1db15b6009c021c1e314b5009e1c28021164206ec023838b161a2c64013800b001200e468a8a7100861a4c38681bd042631c43704043953e32dc2778b2b1a462c92013c9d313ae3464592802703f607fc5388c41079e038c26a8c8f1bd219ec20d8c7f0701009e68c8b2500422c8454f80270376274c4eb82bd0d261a5c386871b037a084c0d18b270dc2133402183bb09aa0dba0d1c5a70a4e163c1bd84d7086626b2081c51300db07445724059971e2b92021c3910519008654f8059163231e43078a7115e600840f38a5b1362077c0ea8adb04e22b94543804318f229c403686670cca2dfc38681a3034e13bc0fd84cb164a06f469086e080b3040c02c83948207040c1cac1df15b5040e54f810303aa2b92081c103161a0e545d28c9b084e2c9c28b81e515e62fa421b8ac2820713ec4e989d7163216b406e8c79074629c40818b2509de1a4c3868c9f04260fcc06484c1001626b2081c3a301ba2e6202cc1e714b6007427d800900b22b0c1d286c318060dc454f8b2b08160564075810293672f2c58649b182be1b0c54f49af98ea181c59543dd953e0f7438846c180120df203fc07f078e1b024a8c19b0332119c4a849ad86de0dc41e583c3082a12024d5c48118fe130422e49a9801a00240a94987930e099a2e5c30f15bd0de616285ca85f70c2c17d4181891a0602068c31706f100a601480d087ff0ad41ff49a78a1a26ca4d2c4a114bd1bee31986fa80270034009470786761c1a267c2c5099d06a613b81a8929f18f44a745698ad235da4d1cdbb16e5172e1a185ca89ff13fc6b6429d86160a722b2c2c50ac926862588e30933f32bc71e411385aa044a2dfc63b1a79099613285be8223044459f49998682) (ReplayFast.packedGroup 6 0x112c4c987c68a730c9c47140cd98aa08ac066427d84fa357449c402980da0c3c01481650a72398456b845e8a7301b422585390e0219c45a6892901fa1f1229cc029089605940368929061e302409187c51d0609f421fc2b711bd00a6224802880db01b44014029888600a2023c4890fe900a6036802908be1c043388539008e23d43f88df11161011e717804708be1c04338843e8a7312b42f6863b1636169c31341fb870e2c3a0d4c0b5111500a6259806d03f6109c1f98b1b0c9618742f680030a720eec225860b0c0a04745888b17152e139c28785b30bb61cac36b8b7f005206a457c8c8115b114e6259806d07e62c6c32585ed000618740fd84270896182c302860d023a2c4458b8aeb152e143c2d982750bb61cac5bf87250352171c56c8b9515f10dce2d78372887f23244a18df11025011e4c98047061e1fa221ec63b0a090fd63ab8df10ee50fb61f683f5070e10f21facb07071a293a1f6caf715f60e2c52642958e8e1d6c3a580fb0eed09a61858382840b135426c84d704d22ec2036c44300d9028e051853917e101b610285ed0c3a0c842598427089201b421b8b4f00060fb458d8b050c0a182c28c8b17162216cc2ed86b50e263a1c57c8a7b191e061a051c4dd09be2fc2036c449040a17b430e84b3084e01b45c78b4f00060fb45708b1b15760a5c305860d0bbe2c4457587330d4e1542036c449040a12cc03680a307da323c14a863b16350a56259844907da17b41fa8abb15f22c1400186050c16183428c8b1716222bac2d98387052901b625685ed00da10fa0b2c2c502c90816102879080db11a403641b5836a364c2b542af84ba0aba20cc32d0c850f561ea841907b10a1e2fc85ff050d09e600082788a630bcc1698d74837316940dc8531167915661968337110114e61348d888a5f13542e9452b890a24a228ec46b0109145e185891088cb025423242059276110c1024513890e2472102c5170a26112c5a781771c32147410280b50f8a39bc44f856511c114765a787c51c320ce425084bb0e16193432188c08a2f110c2898b4f11e2356c37f8b5b12f608c444645138896144c42143f587ea2c6a289c93b11f62d3c2218e191ab61c2c3268d010f8a14465a588e080a701ec5d980530335143617a8dbb03e113e62c380cc89eb2144319884e89df07c418344d38f2e18cc3ca44cd893e1bec2dc894a8997032c540448d8022002408f4465813e005205cc0b90afe19b429c44638bca1622219c30d090e02342ad84651a12118c1e086e90c9a1ab42194465861a1c0438586a90c9a10ce10182e51bad080e046855b0405108e2dd842288070b1463742ed858206ac12e868d05da32ec0d98d3a81830d240f78321080a008411480c1187a100c5b04021826a0414010441f8c8e3332131c2631705107626c8c12883708a42378105182d102e09d85ef0ae5101619086e687a7016c22d860b07e60f4c0f443fd894220fa1fdc619174d0f76195832910410f2e619814e877f01ac06b430589ee0c121d2cc8f14f61cea1d1c0c117810e6e196808887330adc23242638e7a18842ea8b5b094e048c15581c71946098c0504395868218fc1684393824a1b620b3c63f02cd075e6568ca1092a05dc30b84a9129210e4606807f03ae335c2404391892a2f341ad803500fb0d14039807d16cd0a6614c8b8687030cb45a98cbe853f0a7c079838087070ca456f438180be054a1b7c6490591068629581a08537174420e41a187060a6c02e81a084471724308854304461382156c33f095e0ab415d43678baa374a050c0970142005202cc05919f604340828258857b12bc1fe849902ee066c5b0895702920be4611413d864232d202cc13d19f233ec02c82f305d202f41ad8d7d11590ab6469819c853b365c5c14291880a050c0848c42851b16143d8427d8c72117a09fc13f04df01e40b8413f826e04fc456426d92a2096605e8c3a845f33f410a8c3a84530d240608198844b08541a2849903322d840a08471115a01d40fe4215817a33da0ffc1cf18a907f65c48c0e839f02f40e741e59bb634e20edc64701a1013e19f804f188d059e068816683af130424a8c47194205dc30b894900fe105a0e8cc55193626820e7c0bb171213420e6c0390e8906fe1748bcc837b0dec1be84d500120dba0d6c63d01590696360836c83470adc4be416f82520a720b6c48d01fa06b46e2416584ba369a00bc493002d046e25584950991040e326866a81d707041658343044208ba064c89d016a210203ac8ad18b20212039c4ab1bb60672038c4871ab501be186899280db0c840c640638c7a1ca2026c04d182101660c3818905d2013e233819c808f0c2c4c940438bda35e2020c31f1a8500ae5c38b5d1695009e1858996804717ec142401b8862120200bc4ab07c61a7a002c2a1053e0c1a001c01b1642005c5808003071a296c013800515e6000c1c280171602006c5908b19070e2c34027838d14b6015c5c780e515ca1bf454f8bad0d261c3436f81a2800b006c59080171602000c1c6804280072c640028a5b00062c34024806280070e5c0014021844a0672002c003075a2c62001c05916320014538801b1642005c580802314b6007c38886d71a620eec07183ef0046296c0208b0d00362c8400b8b01003e1c4436b8d310776001453880e3000600ac023870f0e1a))) (q (ReplayFast.packedGroup 6 0x84c4278573011a156c10080d7077e0f0406a85a10b4613ac03383b1017115ce2698465103512fe25084d308ca121c01484bb0dfe1c2c5ad864d0ae6188433384a1170e219c25f886c8c4308dc01445738942121c25d86ff16b62e1c385864d0e7a134c2328029094e188409185d5046e189c33585731195189e2b9885e8b9307040f4411590fa156c4a640cd890e03342e480cd09a61194014870b0c9a08fc4288115106a17fe1968dd6822b1c2c32688170c5a17cc2ff40cd890e128425d84a109a6119401486ff0e162d6c3268b87047e189c08a80cd1bae2192313c62710fa199e335890c8c4f17cc313466586862f1a2f0c74f01221d82269c0290bc218c467685e109a617e2316c70b0c9a20bc15b8e431bdd17862f088428bff214420c8551102912fe2ff84be8c4f189c25345e189a600a447d862d0942199437f8b5b09421782316c4a10be618b4332c94b0c87110c494462d8dfe2d6c25f8627824615ca30cc8350c6e21422ffc1230ea917e60f988fa8beb1f546b5881c80871fc43808671008517865c388e08b8732c46b5885a89a708f401442bb919233cc1334029913e144c0148999057511262ad88108577112448f85c308ca112415d86310052178426985f510a221f42fc8e07102517e6247894c8beb269443e45b59ad621f2224c2bb0c6611242f0891a88930aec2f085c308ca127c319861d0f96134c43d808d0b6a112448b45e58d4a04722dac6bd077d16266b588728577247444f85e10b8600a42c485b505762664232887c857702342438e1d19e202bc15d88428b6b16244cc87968b131194243861d093e1c243ca8e1d109e12bc2c4848709761c14337808d0b69178612780288bbf02343e745db8f22121c2e9ce1d1085172625d85c7893e211201fc3ed007d0c9619288508b87093401445bd8f521a0c43f45bb8ab620722dac0d5015e372a2d7c08b011a1f622c9c15b0f7d140e2818792810b07c404242ed86420bb22b7c6391c9d0e0631a838084ff18d42c9427984fe09e2039c34500e504860d48120819b0cac066456188ca24ba146c63b05190e5618b83948aa30d0c4c041c986860722285c32b0b851296252850a895b122425b4393864e2212106c489061e141a021cd6b10d100a602180290c6212b447d8637041a1ea441188a906562e7c1c98886895b00a402188fb0c6e24ec1948631173e1f1442184431c320e4c47042af8aa20b4c308420585720c2c1a84029913e144c47d82af008612b424f870909761bfc385873d0c9a16942b08e1d0ade00a4102456f8a3215ae121887a8ac3213c014881a895b23ec1578043095a211425084bb0e1619342d288750053092c01444ad90a2128425d870b0c9a16942c4824300510abe47d82af09420cac256820d09761bfc3858b5b0c9a065409187a91aae1ed444384cf10fd12b648e88fb055e1f14250848709760cac37f8b5b1aae065409184ad11c215842bd84bb0dfe1abc1c182cb05c2086c60a42af8086210a0a6c123099d045625088f309761bfc5ad87bd170e233a051c177068e17d425685610c2e097462f811502122db40f88529029a0aba021c8fb008618dc49d856b0087247447d80a300860bd62438205927601bc43940438086227a0a1c853110e0c346d24043814623ec43985a50d9e10f4021865d126e15ec17a40a391f616bc01480a31a02052424387c51276230447082b906163a12051c029194a11b4190809b030e34040a484af02f20d346048c5512d210f42f68043028600f410280a309b603742b785e08b5f227c2d6c803061e16a632b85a78da21b1c22f45a58652375a2c4c8710e1221d22bfc94b0dea37122bccdc5124d15ae318850486a703f445942f58ab6168215ec30d06a50a4624c84af057a02644ab4149895e0a4417a8099012609640a4819a85eb12bc148856704da052412c82f48acf0c7c08a81868abb1e3c3b685810f2514762c088f885eb2d8417a851d12ad154613085cf09c1061669281848a632b544838ae68a5f14bc30844ef8b7a13ba28cc7950ece33743cb427384e639da284c4ad0ac1140e42280b5114113f60ae8a34814f029c6dc44cb894213f44bd4465848200a2192c709108109f60e3814d1829021600a846501090836243889680531e4401488fa80930cac28c4029805201240f9c6371275012601480490c6212b43168b9f0a0a33ac192827d169e110c10682610a6207ca106c20d108e209c41787d506160acc6fd427d8f62160c67583250a0a0a345cf84ad0c5a132c13084e10ace150c2848449088609f2265c843041b23044708503113d012601480490f0618e43ca4049805201240d4c5510c7218dc4a640498bda12cc01486310a0a132c0018ced084e155c0d480cb0776083402483f28aaf18e449b44cb8052132c25983f10aa2083601486310a0a33b410644cb805218dc31c8939005218e425983f10c62141467680c9099515464868633121114666bf897a8a0725ec1858e0283f707ec59141f3851a07cc27043ab83522a22106c0cb03522a02024c385075a0e5c1d083ab146629fc53e8a830092146400f820c835306a44194029805223ea27fc4ad0c5907ce0f9855684fb0dac28184fe8053110c01440cd865a0c9c418406d864e20b2014c06d0a9a210c122802900da0c3c24480cd125209f438086711b8a) (q (ReplayFast.packedGroup 6 0xae4443821310fd08ce19487b511821444109c61705d904562438d4f0c7635146d585d5125e127425c86ff0e161adc32681150426221a08ac32911c20adc08a41ab819a022c0148269046606ac170c08b00de187425983f11636183430586050bfa2bac5888b1700060ae415b84e70b66143c2ee872b0e4a1712119c6d10d8e08cc24e8d0884670ff468441ab890e24bc24e84b90dfe2d6c72b81ab0466208a0d5c487093a12e437f8b5b1cae1c0437583290f6a06ac5a5882e84d30334045806f090e00a411a892f093a12e437f8b5b1cae208c24e84b90dfe2d6c72b870b0c9a18ec194826902a22b1416fc129105d0b0636886c7125e0aee24e84b884d3127425c87010dd61ed40d5c1ab104d0606190809b030106ae19082c1035508662ad859c84270adc193811582520b7c6d240cd90060334014892f1aa6045438041ef83820da208ac6710b110336045806f0c2e121c014892f093a12e437f87010e162d6c338864d1cae0334109831d022a07bc10c868d04d220443f682b70add09a61878d9d1b4a08cc3bf42198faa36741198766822b200c243849d09721c0437586710dfe0c3c08a8b4d01f20e0c0a388a28427121c24e823104261f7c13487e884270c3c1c185bc819b00a4037808b125e0334243849d09721bfc5ad8e570e021bac33887d5022a2d34658884701f2209c0a3c5d106ed03361258202811723ec03780cd005208640a3892f093a18fc0b3808b019e02ac25983f10aea0aec109408b819e059c05588030c7e022c1b98a72857733d41e042799a5a163c2948706840718ec6a78c2e819b086447d8279057615d40678029125e12cc1f880cd090e127425b87010d5225b417282dd126e080c43942bb805224bc11f80cf0576176c41142bb890e127425b86ff16b61a1444f41ab835609740f882830232211a13cc0cf00de12cc124863f1af508b609481270ec5086647d824d0f2106ce2e188028303302462a89a918ce061a0b9c1451069051e12088fa822b05cc1fc8dc3030203f4171406f822a01bc22f870b0c9a06cc08a8029125e117c385864d090e12940a3817700de08641a1822d04ba0c7c0fb885106b20ac413c81f50cca00041bc828484330aec08a845f0e16193403782188577045403782bb05c10bd628b88e285c3117c385864d036706cc1ac42bb828e0c84014892f08be1c04375848700de08b465781f1128508b608a806f045a0ae4461422d9c9e045210cc8a90b4a21f20f8c25d058206ac1418dd10c29051e0378115028e117c38086711b3a20120a3c06f102601bc08a8029028e24c4243849d09721c04338806f0b69051e2438147128e127410c81f10ebe08cc3f041f1861e14e425c870b0c9a07c210cc49d09721c2c3268219061e2d2c3f7421989721c2c326832903e30d540d9c2b711dd051e0a38931090e127425c86ff16b6395c0d9885102f2159445441b384ba0ca440984b90e0219c418e830f169a141c07c82b11981051e4988805090e127415d406f805204541de806f05ea121c497862b0bb223844978487094a086412e81770c56175416285651aea208c12e81b3063e05dc1a28c651b122e8c0a0814703e20fec0e284e0843301c4385864d0dfe1abc243862b0baa0cb432b870905c20d641588219048a213a10cc25d03660c7c1a28c65174605040a381bb03e2086434680af08fa0212037c115045a0efc03887010ce23674243806f0fb10efe08a822d00e21c043388d9d005224bc243862b0bb21fac08a822d00e21c043388d9d090e0ef4257862b0baa0efa257c0710e0219c46ce84870e12091440844038c56176442f422d822a121c6ae870b0c9a0cb46eb822d10e50efe2a887de845b04542438029045a090c497862b0bb21dfa116c11508060ef42438243077e05dc3ca856504590efe24383be8807092c3c843bf9aba1c0412e8671063a1d741628b4d035636da1dec115090e3574385864d0832230213cc25d058236846ed8bdc822b23ec10084b304f209041278575022a1392171c41105c60ef21d8c31b0c8e0b243be43998dfe1cf4655877e84fb17646614279846e093c44f84870e1224da0d8c1b10be108b6384876e8403093447d41c9867225b20dbc49d1261051619a896c81af17cc1a18177063e0b140e4825d04c2100c13e81f709c205141bc8dcf036e005414281f504f10236187848909420cac25c85070b261982033c32b061a0e62014c91d0966019c04680290c4202e63188505024100a6014808d0c6213fc05c893a81ab0adc11640b9811a035c05c408d8f8a08040338999077e035447d83b118aa02bc6808791011a10cc21f865e877f080421e8066840324ec100848700de0efa0a5c14b0ea9080610080d508ca00a42598575077e08dc32589090ab60fc45a443c1811a112453743bf81aa0ec62328872842729cc04587dc840323ec06bc23f0051035603384af041600a2033c7c500ce18c40148ced0c4217e403340b98c6e23ea033c06709a6119401484b3017213e41f88575019b2c4c2dd884e8173019c2698465090e128425d86ff16b62e1c05c80cd01aa21cc24384a109761c2c32687050cba19ac2ad85a10af6142446540d5890e128425d870b0c9a21c433588f8819b13e401440b99332019e25f80cd10a200a42698767090e127c25d87050cba19bc38086e50d52) (ReplayFast.packedGroup 6 0x30f403b8d8b0ac60b542928b5e8103090c12880ad0052020405c8043024318e43e540b980860ddc3cd408182820202056c4b106520d3c0bc84b3008238b40a486310c7202e409080ad1a8a1f2c47589451022175415b8129093a0b9474183f71282125c3124149808205940a48329101e12740f881ff100505260b28149100505960b2821f03470ca417941658886059419488e11252068c3e24359925215fc3e242e38df6237c655880c83e72ca405ec581126d024e04982430115026602187c4812707cc04582e306b22dac66c8099012602f21acc93b0652200c24f82f285c7022c1ac831f195e350c02187a50086386417187cc86b30d6440143778f4a25cc3e0435990e61f141ac85a50da21b1c6a98329132a03f4498844312550d662d286d10d8e25921aacc8917a10d46550840d16050cce2148b0e850f0a1c439418b8bb232ac3798d34815f122431b839a811702bc04588c10666158416a809f031612741a887df110e0c9c1764351893a0ca440182ed8c720bca10fc49d125d06d6409887d19fe1e5a057c0af113d062e18e82d502f20d1412e84ed1aea36242f840af9182022c057818b126e06d40f9418b811602bc16a809f031615820dac4b105aa16fc2e78dd90369027e0878cd91a22027c04a8467187a066c69981708317127419482f3100502be3c888c101160d3c0c580af04a900de3028036815f0b5419485bf1a9a173c2bd8c55015e00dc439821f0d6219c4143ccff100500de627803719b107c67168e2f15bd062e045893b089624bc0f88287063e062c5b58e1908ce2d94201863705c7127c194830d15bd0a1e31b849f065238b471a8ade83e318dc16a8c4f1c5a195c36486d10e7a1b1c655835f12ce175427681f108a621820f8c6570d9619c467f8c4f1005022e04587c48233174408c837683d70c343d3408b91820b8c44f859703e207ac045856f056e23820f5c1f109620ca431c817905da0c7c22f86ff0e161abc3268dd716960d6443282b118be17bc143857b03d50bb631c8e2d0b5107c631c804305da0c7c19985611ade127422f856f0dfe1c0415b873d0dd632fc4a181f111dd0cce2cb834f04a90bb62cb834f065218e412a8561093a117c17986ff1b52204a171c7c505c60bb449b42f38912172a176c2ed0c6e341c49d42ed91820594497889f05e61c0438586eb0c9a195c2d28309061e0bb443981f1890a07c2179c9671aa60bb64948caf10050b8e49b889f05c6080c0f942e5856e04a421586f70c9a1aec6a442e388be1c2c3268b4b0b4a0914432422f86561a1a090c6311b56048203cc079027605c4082810d045d04de09b8df68523073c14840f785d603da097c0dd18a9041e06d8c5480c301840a740ed81da2f1206ac0d50de604ba05ecc3d08d2119c0ce819b05e602f412c810701ed0b861d9865081ab128c06a42a585d60a92136c55307b5026e359821e810b026c12c826d0272021216ec10d0311086e19686d283d707ac10d8c3e850f0d1c317425b9bea19aa003c25b000d09f64cc892e83830d0c0e082cb0be2101a13cc31f1a220424456818c83af1e643dd81010f5901fe21c84a91292185c0bb84951942075c606807f085d09a602f81e8844b1f343e586350f7906061128cb081030c7c30b834d096206046048dbb18aa17344d48d8d1c422f0c04080ad050e35e210ac129024e20aa0a0cc09042a31540a088ad0ace0962110c2bf0c7e17bc52c82210aaa09e20d9c1b30fce03fc3fb41b381f603f445c41158c760452045c5ef1af20da4294825d02f20d1c30b8b6c80df127c19985d900de11846a3406f995604a413e4043923a010c045855700dd022e03780430052022c0d986311b36121c122892f093a12dc385864d113e12cc13442c1856e08620d9c0290366010a134c87304320ae415b88c1022a238210cc30d06520d420d9c92f090e1294421408b80de07cc021c8fb0086022c03781b302ce085a0d9c04300de18c42438029048224bc24e84b70e0219c424380d10365010e021821911f601bc3188e0e84670c6c7024043890e00a41198905093a20d41348043096d09a6014806f043208cc48286170c62121c25081270db21fd419a83310a02223446788b50a2a3342119c241005224bc24e8487046639c42fa4233925e049c24e8487096e1b6438082dd066a19c44018d411ad61dac11e88528433022c10c422581f6357a111c317059108660378217926e18cc49d41fd842e2b020d5ca77016a1e420a1c129024e20a208ac5ef032e195416285830b0a088c22e40d5825217645b840cd842a089405d8d6303fa2e241758099115a376c200408b849e23ea037c48700520b04014806f0116033408a81ab125e12c40a1820b04320354119830d1b4a10cc3bf40d590f6035446f4219890e0aec382865d0bde35e42bd89370ade15442d082b9121d050e10c81430b4a08ce5a58864843317bc6bc857b0426229c10c88528427169443941ab805201bc04580cd022a121c170821305761bfc5ad8e57047206aa109c8790cd6212a08ac487058218ec08a8dab1a9e050c19485a50f6a21945c8885a822b121c1608487022a0aec37f8b5b1cae210a0d5c81d0b4a208a08ac1150b0e21e40cb830d1b4a23a208ac8790b4a2292066c48700520b04014806f011603340d58115046208cc453856f1696))))) (q (q (q (ReplayFast.packedGroup 6 0x353c11f85f88217042c25641e584d601bc00f86311bce07920f5c25d0cca000414241e5842e007a0e2c26b047601ba0dbcded0e0106d624f81b6835709ac11b806e803f007c04c417387da244a00fc26b00de08ec00f414583ee0de200fc14504d601bc11c83bb02920e142a58b2316360e841d683971606297400f8b0e829312cc1f98b1a828b0514135806f18aa051e1158534828b09ac03784b3046e192a08ac15b09f9024e26c84d50bed01be3e28093062e01bc31882c9012601bc0a282530229051601b889f0056210c093842702a2032c0d54115872a085a037c02b0126227c01b806f028a121408a833b03ca0a6c4944115866a05146a5868f0e8612142448395022a093c2138caf05c6204a08ac94316b22392037c093006e227c18b806f199e12cc08a81471a060b3c130414789660c7408ac3170c2e04540fc406f812600dc0158395105e01bc428401f89d23a1c00f8b7c81271f140a38245006e227c0158147029223ec0498caf0c6e0ca40b98d4b0d1219c40e2825103690716015889f0652352c5ad86c9096604541ba81ea82e712cc2138619022a05444178129056e0b4c55a40938c6e0ca40218631084e12cc0e281271a961a245ad86710d9205cc0498219102637144a14219822a054422e854707c2092c69581aa8127024c08a81eb1b8a2394160887683d71f7416087ec82e70ca40e28637008618c436d80f912be0adc25981eb090a05ca0f5c943022a23920b9cd4b0d16148c34486eb02e5071602184b30c32211c08a882f02520adc0e285710fa9071636d8b4f01f220740b0867d043105ce4ac85d5084e12cc664841305621704308854708b905260a4832902e6352c5ad86ff08bd05ce0e28caf059e0aec385864d048a05ca0e2c1490086088415d87010e1619c43268173169e211c6e287d482e7386c0a4c833028a0524023414382a2050c56241478056227c01b81eb028e04843dc817306521274179879c82e71ee40908caf0f421f2c3e484850a161bb4091812d0f9a133c3db4147808605cc18383351a961a2433888fb0c7207144088b4d1b8a03e40a38940838b18e4183833503520714156417382e60b941b4808d10050da624e832905e61f520b9c2e5008e05ca172cb4f008507ae015889f006e1f140f582e5060e0cd409383690c7220441bac48909490da618380470db10b961728489059e011c3ee83351c7e395a172c14505c907ae1ba81eb06d232bc0d4837683d707ac090c1210f7907ae1ba83350f7a07ac65787c883d7127424281eb15bd0da61ba8335008632bc1bb81c511f618e4156c2ad11bd0716318831f02ee0da462f8a59038a306a1bbc3351a962d6c37f86c9028a259c72285a510ed0dd618382e5195e0882183c84f0c7220d2172c2bb0e16193470d883483cb03e419a849d084e0514093846112ba196c15885d50d7e39545d1402b925e112c01541838e0219c437f8b5b062a07940c140a39c3a1d62015c02b05ca028c12983068127250c0498812860f227c1838999042d0d662508e2f09721c043388e6f11ca219435c87ec860f26640148ccb126e24ec1838802814700ac44f8037049e266410b8999088614ac19a8e1d1a1e028c281855d0b310d3e27a831d909e214426688468427084c42240858ece207404287d4860f122437642af89121c22130c84f0dda2142109c581108100ae497802b042623ec31b863104c224ea109c02b055e110c47d82e5113e14ac25084b90e16193410942af84961582146c4a109721c2c32685a50a7a1f62130c2610bda0a343d8858309c2150c15742e5806e210a167c4890fa900ae01582bf819224da156c4a10f960adc0928d5712ba2d6c07c86c9167e086443d40c98c7223ea015c92f005624da051c0c90f1d00ae44f803711f600ac22580288057112c421802b0c861214376893a8057110c14384a100560d64401402b863a128459f80a30f8a00ac47042878a5621cc124c30d17cd08862428846843f0c344b841e581f207920fcc4cf1be60da41108475000904fe087813f19b107c671c84ce83cb0b3c0ca812304dd045631d8b9f0229076e0968e6c830f10a40014037806e227a085c6f519fd033606681cf021606646d780e681df05e4202832100422d946dd8dd90a1a13bc0c383071af203bc26c85bf1831050667a885a827b2f542468bd2813f231c31988c8806f00dc460408b991239ea03bc1e51b6a311201bc1f1072a01dc1008077011600dc0f8809f0f26090404f833f19c2359c497849d0c6233d443e409f8f2212243848241067e33843188d67125e076c24e8cf510e100de47d8037100a00dc0ed833f19c218c46b3892f08a604f42dc849d1c5e12d201bc33f19c20b3c5b5809f08ce00dc6e5408b811601dc0a0863101a207c603b88fa8283050447d4149890a32bc48041418f8a0c5c021893b0282076c65780b91b0e24bc0a4806f11ba237c2428708828324ec127814108bd059605c802882930cfc15f8dbd19ed050637f873d027b1bec40040b98936311c156818c815b11f40fc40938d7221f2045c08b00ee0802045c0770116085c0ed88fa811701dc045893b0f22127c24484b90e02024c12488fa812719c40bf8286811724ec19b8489017a193a042c37519fd020609e8ca5080a0414235808480ef230444f808b012602046048c550176) (ReplayFast.packedGroup 6 0x12c02c804f049a2412027c08f009601e40278075049a232a03ac4851276176472d404f809601e403a8883011e012c03a888b06360cfc01088a10316048c0278c45021a0962047c04b00b224bc03c8075006e2384185813f127501e6166807880eb082c4b580bf08ce11c409c8135115a01d416e80148097012c24e8089889624ba025c04b10ee0514025878b19ea2022025c44b01120d342588145015e023c497849d12ce1bfc38086f10ce237c402580d6811f02241a684b1021e06744978123011e259a087c7f1015f02bc2428089125e12744b387010ce2043c6f8830f19ea00dc003840b10aa0c9c56f410f925e259c385864d021e00dc18586570fbd043e49789670e16193408785170112102c3f5410f925e259c385864d0112001c3eb8dd7064e102c3f140af81120d342588145000e1e344b386ff0e021bc433880af07ea012e0ce8123009502be0a2878d12ce1c2c32687010ce202bc01b8df1034502be0a2878d12ce1c2c32687010ce20224003875d1be21da4057840b0ee102be1938dd6811302bc044810f125621bc24f8cf4821f02240a2878a815f1ff4044c145100602240578df10ce21c044b3892f1ace23ea057c0af000e1dd424f80070281035e003877319ea215a057c0af1ace23f2057c007030a06a2044c803090a022401b8df10ce21c046ae80371be219c4365830f0cae2282044c803028a022409d8113015e37c433f873d01ae0d7a057c007021e02bc42c4113800e06a4338870112ce052c4974089890a044c044810103220acc4704089865a1214003810f01122162089c007035219c436582f5022506a66f8877b14d221720d1c7510b4a1d4a0a2c24d028a06a42718925035606a40a288f5093a162c0d1889883630acc10641ab8ffa06a60a2858b006e138c4018df1030b19c43808967125d060e07c826e828b0514494417199562d4428b41458472200c22580371be219c43808485036a12e209fc2b30435044e00388c8821f001c3ba40d78baa0b3467440b7997e24da047c6ff0de2012e1b38d3480570acc15e40078056001c135804b006e007c7118c4f059d00ae05b826b0096227c04780070056127401b84b90e1619342d28834816f0e54003826b009600dc44f824f0649023e135804b000e00dc40e4007803e001c6cc80b7011e09ac00f80070096227c015849d084e387425c870b0c9a16943c1813f035502de00f8007021e012c44f833505aa3874330812304de1daa047c26b003e001c087804b113e0cd416a802b049e146c0b8808f066a198409688df0dda23ba047c10f063e07746304007803e001c2298e2e800f023c003811304d6012c44f83350056127433084b9024604b438584cf0289023e00f8dcd000f044c135804b113e00ac06b8183051e127425c870b0c9a16943fa849d09721c2c32685a50e0219c40f68d25030a023c48683350cc204ac68780b70c26001c72d418384d6012c44f802b0226035c19a849d0cc212e4096870b028b19342d288ce81af012c06b833b04ba09ac44f801f05aa00ac24e8e1d09721bfc651824d0f2d035e135804b0056127425c889f066a19840968113003e035c0c187ec8227012c44f8335028a07c40a281130096227c146886a82270974135801f05aa012c0158317022606a44b3887683530cec12e81b10dfd0516135804b113e00ac19a81c68243366471740ad88fe02b2003c5d7000d012e00f84530095035e06b87ec809704840d4801f0096051422581c5103a08840e4821909710726385864d00da375a0e2c121035208dc41a41719c7205c20d5c90503b6233a0d4c01f009605140e281ab125e06a4124848504b623920d4c04b003e06ac0a281c5125e06a419581c78cc204b44324145821e0c7c0bb825d068605144ba41c58896007a0d5c23711f504fe161813e8353121443b404b90e606ac0d44007894212e437f81750cc2343c173804b000d06ae71784a109721c2c32681ab038a19ac11b8782838b128425c870b0c9a19ac11e88fa8363328c43e41ab90e6200c0d484a119e906a609088428327177c3e88818828f12842e341218472048462a8147024105260b58c088243007c22d84b3122a08ec0a44103890a259c1fc840e81af1dfc67a886481932aec2148b04803f09ac0378231003d023624287c8803f071400f406788c2064a00fc099003e09ac037808d00ce18c406b8103035232bc36d8ced01f209ac0378121019224244a289410656257c0938dc7056e17542a888de8207019c0468631063e09ac669806e81af08dc18340678f8a035c04681ab0db6042465782530d560c7c0bb806704d601bc1a1825d058a07dc1bc81eb050a07d400a81c7036219a2033c0671cde233c08188e480cf12842428e4510ee019c47240d7811a094c135806f0886035c2958e6f11c10236135806f011a08dc15f408d8f8a0ab413081ab039202343fa880f047e1f72046c26b00de06ac244808d121a39bc0f788ce83930ce414d81c90fea08fc40741c9891202340e48904855b06ac130801f04d601bc42587d5106a1274179832d064e21440f7882e853721e43ee848912d90986129826b00de0984221835884c317cc2a84253803e210a081c32b094212144a5896d0e16040c431423f9cae2d743354219893a0ff20fcc4bd0b1907965de8e10803f007c135806f03ca)) (q (ReplayFast.packedGroup 6 0x114c3a6402d825a019c016801f00420504096801f00931f1417d8443125d00b6033832108ca24bc24e8b4f0086045c096830b011a213c71187a1015e01e4024882300da0254016408d926e144c046406780ce119409681459086007c1434067825a007c0338021003e042c3e24067825a019c4978b4f093a386411a830b003e016456f406780ce24ba046c32b061601e2033c12d003e019c010808d02831e8415c856f109d023600f8021093a0c2c17d832b011a2b7a033c92f169e007c0218067025a0c2c1188e19093a007c02c8079109e1e544b888a681df026c3c040c1869a12c41358617003e008406080ee8243032c0904139803e2d3c010412d813623ea090c3ab0f01047e078811e822315bc3e94029803e00a4232802080db0cac036405986560162085c84305f624ba023c8f31c8a04440234103803e0084081409b846e093413e8341003e026c02180e709620a7401b89870fbe18fc6d58dd308be1fb42ea86ff04ae0ad419781290cc5039e00f879108be1bfc5ad884312f6227a04dc2410135027e00f8791100612242e94027803e009a04dc01f00cf00843e240279996026200fc067004e007c0a08842803f007c033c55700ce23ea013c0670bf1007e03385f90c62026c69f85d5198e009c00f844b125e04b4470409b913e04e4013801f08a604842654027804e2302033c24f042e0e54033824f004e18c404f88271bce00da033c24101ee093c013809f133224bc0a2810b0f66039c250863112f602d45ad809b0dfe15ec31485d500ce12da085c24f01ce009c04f8999125e146c08587e8828b009c42d40e7804e039c3bc4141804e18c46cd8036804f05040138216821712740854141804e093c2fc413b814a36e2024c4991c25009e0248027057d01261a086310466012204dc97b016a0cd404d412d866204b42af86d8809304ec4cc892f100601243e2413b933224bc2298e2f100604ec494413f80aa053a09dc49d0a6d04e60738790809312742804027849e009c0738203009104363e2816f11c1012647d80e70f22009c0868cc7009104360138631021a33b469f82190baa1f14421829911c10436013804986161f14421889f05720122013c23b004d030e1bd8cb309ba14ba013c6310896009c683856305b61524225810d08b609141358913029207a448383730371009e47d80e7125e152416d8631004e114c0cb83470bde15ec3088791027206ec44f849d108602d410e80c282730aac153816b04f607a2013c92f1086009c4704137816222d2073c24d01cd04d61758e5c8257075c087835282270df4563805d0331043e07d80ff0fe504360d08d4481cf094415f40cd81622302047cd4305d2134404e80cc80cb02646a1830909a203e404e82b9011e0cb4242816300ca039c0e789288207001c3d7410180961f1204cc09900970084123802b91f600ac2a6804a809f147447e402b847200ac4218d8b020623ea015c02b106600ac0a3810d00960c3c40f884507022102015c10d0966112c0da864b0056222c47e804b09121cb447c402b836a013c2c8804b09120404730810f165215dc0d8802a821f398402581b50626122444d810f11120acc283410f82e2220a080cd01036a0402086c24b004104162ac888f065e2342081c04f0096114c22f87010e1619c43268df10a2e2392080c04b059a122409d84b90e0219c40c18b4c81031474445404b8096091c010404b91f6200c0108ca509063564040804b1181020640180210102210a05fc31b02c902e626c81c081670c6c05c40b182ae007a037c26b00dd010e0ab8042815f18e41c14085874226b203cc63915bd013e11c80368043114c439892908b6013c127844b017e0214027851b05b212140108007125e213408080af020601e470e80b1046e224a058c04f05b2146c24280af020638744b386ff16b605d439e83f906c20d8c11b88a71152184c69484a719b6194c05880b3025615f41704079809e146c01080788207259c37f873d009e00843b387870a321e5c1b0876f07321e2419e82628203209c3bc8e1d01ef08dc44f4079846e01e2042c0bf004203dc1888803090a040406b808481ef02fc2258007125e12743f48cf50ef1035e25081b7097102fe126804e815f259c38086eb07f2001c081841104ea09dc298408f893e023a050c9671231013e47d8873009e169c335408f865a141a044c213103d01e61a7882280eb121c70e402d8bde00b202cc329103d013e010884280970c2c5f3402d859a38541a1813700290086229802080571274471872d11bd0086494802109c624bc025802102ce00b401b8d8b093a013c24284b50e1621cc47088fb0c9a00aa027c89f005b0084271892f093a1214604812318aa12d437f86f11a6a17541158d78804324a4027804b127600840168089093e121425a86ff0e7a32ac4708b6502760d1467e82cd08ce0d546c28b8105d623ec1b282a8805b24ec0258281125e127c242802d096a1bfc39e8cab11c100b65b2813b059a0164233810d005a0622010c44b009624ec02780751c1a126c00384b300f223ec18d8b83067e0b64666841f188e008404b80a1076e30f403b83d3188901e624f8485000e0cb40aa8ade80eb383403a8135074630f203ac34904520674082802108de03da02ccb650276106a027c08f009e0934480404f811e) (q (ReplayFast.packedGroup 6 0x2f449d40d78c2e035a04fc123013d04de31a85fe816f05a405b41059cc2041205cc4df017104b621d8422809313ec024408f811e007a095c4950e7600bc38e40079092048c40688e7000e240a091c445003d001e003844d124e0adc09285708243113400f4119889a13142608c8482070164222809902a101ae035891280df15d40818a6f00de213a02ac0551b5e2da40a740c98192244a08bc089024e15da08ac91303f62c0a066c1570199044616283790511043e654801e821b0ebc0dc891282170d84489407980f210742fb410186f6137426d81008207064c2f0876482030df40078011131501de455811500ed03ee5478a8b14ea30b454e40ef88820db2076cab902b22a52073c12705bd0286050821511b1035e00c80d18f1e1e0c31a8796819b04ac08787e4813722fc07d809a81932ccc59b838914c1030e29f85431cf9030636586710af10206040891a817f0e745f240b7884203b2059c2e91b3d02be55f80af14a902c668f8066815f056454d40a3957a056454c40a1842a049441c4081923e160444a404f8102013c447409f86f632cc2938062813722fc07f880681330c6c1b740978b02238a04ac3e50e71023e654889e811b1924068407989aa377203bc8ab1472057c5454075972607e2038c87d129a156c491406f8b7620ea036c7db08921fe2033c98312a605644cd406595de29540af8a9a80b3256c00f404987522ee2023c30f1852371201fc63d007e010e1a58c9c807f118c6734037892a3442003c007126500b61e78c8e80530dec29080c2804f116400f40218c92007e49a8007800e033400f4007800e007c01684190da21b1c02c400791f608dc003401f8f8a007c0108231000f227c003824f00c9001e0168047000e16440138065067e012406780290086055c01b826b0966126c059831b00ce311c0c686f90e82025c03b806d08a20fcc0898b15004a182c01f406d805a009c01b801f005201940038043016624bc1ff85910bce2ca41638e9a80cb00b40148027006e007c47d85a708310126032802d003e127c6a88049100501960148027006e01240328700809301bc0148049004e010c0168037003e02cc665878d07fe0ec2024c029005a009c01b804911f6106436580658ce2099c401404980de00a40218157004e01240368790809301bc0148043005a009c01b804907ce01c40138029005a127c01b801f0972019472240718e16193420c88fa8093127c00f804912961e2a024c0490e1501be014802d093e009c01b801f00de200c133867f0e7a02da037c06f000e00a4021802d066e007c665855d1cce188a037c0070b2200b400f84b30c9607ca024c64d08321e02023c937055e200a014c7c5003e0084120802911f6007c2d64029808e00a43e2802700ea24bc016801f093e2f8403886ff0e7a0cfc20f80b6805300a4023c1390f8900a603787c5019e00a4497802d003e009c01b804900e21c2c326804711f501c600f8071014101d66b380be80df007c080879080db0a441f3808e80cf0cfc24d831b1706311c37c813c809703fc07d880a804f210c44f801f01ce012c03780270912019c460831301f6035a013c80301ce094400f802d0942039c025806f004e01b41858381126d01b600f88bf1cce1bea013c01f004e14747338cda8093007c0244059803e117a023c30b0cad00b6003893a805703240014007805a00ac00f8231000d00b600f802d009601bc015c02b118100b60158037008e02c4412809b0056011c058889f005a007c2508059175225c43bc4047805600dc421802b113e00b401b801f008e158402c806d12f601d45ad86ff12ce01e45a7809e80f3007c2a687fb02322482036c02b113e00b4023806d169e39942508329003e0bcc051406d80b2158444f802d1c660ca4250801f09761bfc5ad8d71032a05343bf4059805a00ac44f801f0eea153403a87e9169e22ea023c4a1003e001c01087a3043e1d22016c02b0136007c016804b00de22c2016c02b013604dc04d802b006e040c023802d1065011e02387bc805b227c00f8e1d01dd00ae016863b003e00ac03682b900b234fc3018af480db00b431d801f0056055c04d806d09f2353c6638143125d01b60168251005a18ec00f802b02ae026c1018120805b00b411c805980da00ac00f8489025a25e4194889e805b00ac09682b9005a3024091806d09120602016c12d0056007c01684891b0500b6015812d005a0164497844300b215840a240598572007c17d811080571f1400f8021048a0164096807900da102c244801f013600ac0108561093a12ec380870b0ce219346f8851708a6239203cc93700da122400f8021013600ac1858561093a02bc17683271b16221a036c02d1005019e00f810080b300b40968843003e1534401402d803e00b404c812d00b2019c0ff84430215019e0968059057200b4033801f0132134407c8c0902460584291870308bd019e096805905720c2c29588430942007c195850680b3007c080802d805a030409680590c7610f46838d4500da24ba02cc12d00b20ae4033406d8baa0432033c56f126d016601680c10f8901265c68020805b019c096801f005a008402487a10572393a024c01f00420122016c02d00ce04b4185801f169e08d42b08059093a01b47118ade80db127400f8043061601b44b8889e80db) (ReplayFast.packedGroup 6 0x12c1f187c5014e08444c2805f0365012e08e8617044a185c4c280cd013618d402580fc806b007c0698459025e00d43e240d3803e00b40118459089a047406983eb052a2612069c01f025e131c030c2f91c0a001406b405f8b5e25ba016c01f0046131c00082f905fe0b441458005003e11642268deb08aa006430b8e0b005a035c112803580d62552016c01f1c16115422283e3018631ec01a4023803e131c17c846d031a034c6728caf088a115401687c505a2008c1f180c307d609146f48bb7006b0df40b94023803e3394236835b0212111406c84550032063401a86170292035403f8061024e267400f844500020be417f805f1a5e0544011866881b3007c23982f9072206746dd815281ab006430b80d700fe01ac06a8bb312a9034e00f844d003e115406940d5824e2672069c01f08da0d6c013848d088a0df4236818d005a0d6c0028027091a382c30d81728183120420b811e816b007c00c86310e2d024665c801e811315241f7408795962b3409c8ace80ff20d4048884e80f317a420340598182007c6508087024624bc02c80b501ed016600f80270f8a048c03f805900f202640a88237125e093c2c880890c92039c5694079849e007c013812f024608dc12087c5019e24bc6568ca1006a01fc060831b00b218c4164810305ae0b7c41780791cf616440448a79089a140c06a883c80f30b7c51e80d901a6036c03c8a450b3e213a06dcdc110a1036630081d5148e0a4c51d40d385be290a05ac0b501a61a12060c01f0102115403540bd87f205b205dcdeb0df902b655c8abd02722ada04ecdb9031d025e397818a812b124c618404795fa2c7409c8b08800f001c57c4041906e2eca003ca51027a2c12002c1210082048c12688f702460104002884b04a2007c00380470e7e038c040812300820014126824304720cac24a8681029221cc6eb86c916b61cf44a384a7022e336a023c123008222f4040809d01fe0ae419582050d9a148c0b0812504a2048c020801f0472251445288e904fe253c4a340078472010409188a504020014091804107ba0944040824d0486007c023893d012e253c003404784020014091804107ba02b41288081049a090c00f893f10f2011c04b848f056e253c04a88da815b048c02087fe813b048c0208924812f38b40a483570d9619c46e1880e80e3110400f406d966629840a18b3880c3125413c404184a202041218097015a0104030820100e2395c4398b5b061a1b240a58e3680c301b400f8455089a090c04e80410aea020404b8127084e00140308157157e20dc6978bab00c901860408157000a007c01b899f02122afc030804e80db007c121809d008215d406f80e50e7e2c4c02080ad012e0204121820100e201b472b88730d122d6c33886c91ad604dc48d40418486027405680410102025c1008e571c5a2d6c3648e37029624ea056c01f095218f445b8201048602742ba80bb084e00140408157003e253c0a88121012e049c0568abe8177007c24a873f01c61a02056ce570d1219c4716806d045e371415b88e4812b025400f409d8102025c1268243003e23ec0aa8e57045e2d6c15b82b90d9222bc45f885b129e04dc4644097800a210a048c63510a1023e09e8acc8103007c22c87c4809f295457e813d161100ee52e8b03027a2c3a002c2510102007c00284590f8500160278081000a246c01d808f04020e4c21f8d64809f0204002891b0076007c121834510e22d9c04880dd01b229b2002c03b02fe020400f84ab021e05e4126824309260f9445b8631012e005c3408455088a1134305860d0c0a116400c87c3009e0d145b3819d0226036c06c80bb021a01cc6408e4103d20c8c14f8005015a08241ec404f862a041404e88cd009e23fc48180d5121502760608356812f007c25588b70c8a023e040856a8077007c2558179025e023c24983e5116e18c400c8107012e1344020809d1d2200ec1ea80bd07ae0ed42d58304820f007c0478081002e2002047c12f04a2023c0408800811f007c255849502be046c04b844d0c160e94748810d01b6037c4ab4081803e043c2cb8081011e041c604812f004e05c20c9c14114a105c60e881ad0246253c2928170825f115400f40bd812e007c6a184d10082064c0cf408f811e043c2cb859101022c5204bc01f17e625fc06c81be811f023c2cb80bc8103023c10083290b2e007c255810f04860f9406e815f025e009c5b087c5068a065c04b80810b020adc43a8d651009065e00f84ab01ba2d841a283e507d2009c5f9810f0b2e04bc2c880e5032e295c0cc8e91161506660a0813d163e2bfc2208068832f2b1c4d4819594ae2c2c0a0813d163e2bfc2268e4682e31cdc4d481708327036c01d810c80db01b43ec855b0ff505ae0b58a5081fb231407e87e883230b1412e81df03aa39442b6418b879a3084383418995d22b9c09c8aec830b2ce45998139166d060e5d7861083032c1457c8139162105d61388ab082e30434226837082df2d045a2813d14d505ae588814315f105a651c81678852293a0b2c44b0349058e004837082bf007c24a84ab01c603744ab414d95e2295c0ae8ac0829718d449b4149928e241431a8944814b20dc05283ca828f042c41e40ab80d628e2037c0ab00dd05161c7891282870e3448941418716244a09ec389122504e61c38912817b)))) (q (q (ReplayFast.packedGroup 6 0x1f14093807e80cf04bc0908e471902048c013812d176607a202bc057004e083c09781211902048c0bc815105de0bf4141899b130626d43cf89ba80b324bc4cd81871385015e0bd8179025e04846408123004e015c41b813f029e391c1344057804e083c73f81c31a4e019c3e240218246048409780fc801704bc091812100b203f4046824d00ae01bc005812f00420212046c059010f048c0978e68804301bc083802702461f1449780e7025e048c02c80210242025c0144059849a015c03781070016009c09187c5025e048402c810d0c0224bc278808301ce02642f240839596023c5204059849a015c037800b004e1f1402c86c309e10166097812119020084126805700de002c01381230f8a13c401e842506e2184402c80990a76024a02cc11d178a0c5c12f4057811a04bc013806f0016048c3e28121049e08dc0f3805700b204c405f80c680b300b40844057825e009c0ee81e7011a01bc083800b0042048c3e28121062e24bc041802d01c6016404e8e73039a08b402b80868107048c097802703ce048405d80bf00de002c01387c5025e04846d183a701050236010806f0119031e08e8083810606140ad8086811b074c063406f801600840138123025e0484037808d00ea0cfc02f835d000a008c175801d125a337c062c1e70301023641b824d176501be013810300160484046811d019d002e11b802700de0484091812f0042002c7488005018a30940ea8611019604b43a28c8901fd032e0978172818b0084013806f0242048c097800b1d22000401a80d3000a0314065815102da18040f4810502e5032e0bc80ff067e0edc6ff89a3090233540b640c5849e001409783ee811b00840918027011a088c0a8400b800a08dc005406f846e0014097824f07de00d401387c50242032c037853b072a035c2f58db3023a178c39b8e01063201dc1d3813b07b501be06585fb024604bc6598601020e00841278035000a009c3e2812101f607740e980f71ce6031c09880c500de0426084831b091a0272065c1070042093c002802702461f14097811f01f6074c06380ca81f716440a6811701561572065c24f023e001409783ef020e0084000803501a6009c09187c503ce074c05f80f70c2204c4062806f02ee042407183c7175e0462037c005025e009c12081d303ce048405d806e818b1644065818902b62acc0fe8a7680df048c497812f004e04ec08380c5049e00d406987c500de04c40ac811f0b2203ea0acc107049e05640b18c5d01f5058e0108ae301ae1cc42a7826c82b31cdc06b8092826300840918121074e2fec26c84d50e6e184406b85f680df2a2c093806e818f0a94164400b81a62ecc00e800b106e0cec6c0405b80b6031a096c83702a20a8c077c7450c2102be0578aac81d300e41e483711a16136400d40cf8e321f12066c4810187302c0968610815f063c555408594822b3c0a18aca80e301d402f40658852299a027c02300bd00960128a55009e0192022c001006a034c63d803d08420f3c1e1808502e2136402280f1019a1022032cb0902822c72027c065004a013a032c6c3004e183c03287c4809b00d4069836d06d6002c26c84d713120ee40b84045807a03c438e8e4a804b00940228a5502862c72022c1231cd10096026802515fa01144e580c3168d01160228afc809b2bf40de80ef00120dfc26a807106d5011627d8e690cb200240388370804b0094532812302c5009657e8025008a06f44e580c301fa108455781591d222b42022c025139610dc02280c31625011663d80ae804b272c0b280c3019e058c2138071086a10dc6408b2515a22b647318b8f008a13ac5978297009a1a843518b7f0cf2069c5f7813104d62abc074802482c7048407ec37d02c60dea067c0cd019e03f41be816389aa058a0b2c7c5019e0592061c03501a60f0c0618171085a065e1be837b002238920cac51f09ee178c01f8b92831f050451b40c38186034c20a8170831b10c40b8418b95322a5409c8a9282972f7c06f40438296010c60c417f8242048c23d8479023210c403b417585ee0bf40bc81230c0215b40a84171890200061788000816302c43e2408382e22ab202ec17901b6067402e88d70692020c63f4171955604e4553416d85920cec5ab416184e605d204ac02302fa2de200fc095003d057e0ca801e8207040c00f412b8256007a02ac055003d046608c801e81df03bc00f409f813e007a046c08d003d026604c801e806f00dc00f403f807e007a021c043003d055e1d2801e80fb01f400f406380c6007a0aac681003d046e08d801e82971ca400f407380e6007a00bc017003d04de64e801e824b253c00f411f8872007a089c961003d043e476801e821332b400f410789e6007a082c3df003d03fe6b4801e81fb115c00f40e5979a007a071cca1003d037e5b3801e81bb190400f40db97e6007a06cc73b003d035e4a4801e81ab130c00f40d38982007a067c44f003d0336223801e8187124400f40a78c8a007a03ac4ab003d01861f1801e80bf132400f404b898e007a01ac4c5003d00b624a801e8047124c00f4019803e124c28f80748003007c2638023005a04bc01a800100c2007c22c844d023a111409783e301860fac49680bf052a26444c68139131d000600f8035005a008c22c844d023a04bc00c84c700020c0c17c80cf1c0a) (q (ReplayFast.packedGroup 6 0x1c0078e6900160014030804b0026009c010801b078a079c012803b0f8a03440358a570b3600f201fc61f127500f602880028043048c097800f00020014013812108ee11ec218840902320034010401b8002034c002802302e202540bc82f702f60c0402c8b771bc6053a00cc123025e001c0078e690c02018406980050046004c013851f032a00642c8858d076a0f6c00d817102f205dc02c82310149006e0038023002604bc0078061032a147c00c858d076a0f6c38f8123000a0004013812108f610c42048119002236e400f4019825e001c0078061032a151428f860101a6012c01180130246009c090803f026e010c3e2858f05ee0ed468283db02fe102400880e0801f009c3e28005000e008c007860b0246006c013801900e20542019c5410a8a39f403a8179004603d40798dfd16f5006600781d5024a004c091800f0c16006c3008607000e008c01385490a8a15040ba801900660794075803d04ca11bc02f403d800e002c270856904a900ce73e80070046048403a834500f210c46fe84e0805b123437e401b801e079c09780130246003c73480c901060574300816f02ce24ba007c013025e003c0868e91010a00cc040400f802604bc09180bf0301001e009812f0246009c3e28007007a006c0078035005a02fc019c06d02ba2942007c007024602fc00780d3009200f400d8007004e1f140978123024204044dd815d12a5003e003812f024632cc0198049007a006c0978123000e1cbc01387c500260484007804f02f201d4080404f80da057415580a1125e298c0938146809b01bc0a44049825e000405a403d825e3a44003402d825e048c0038ba5073e009c090802d006a37ac067401b8246006c0978e69000d00ce04380068037001c009812f02460484007808501a600d4000899b0201005e08c80f119aa060a007c007024602fa003c00f000e2aec01387c5024600f4024804f002e24bc0908127107a02f43ea4017809e012400d8601000e009c3e28013024200cc026801718ca0472027c123125e013c00bc01b025e004c01387c5001e180400b80c902de057403240178036009c3e281290092181c007812f0242078400280bb1bc22b6400b88ae809f009c3e28127000e013c03a869c809f04bc090804f1079012600d860b001e009c3e2812f0246048408d892f024e20f4024804f821620ea024c01b0c16003c08d80270f8a048c4978127000e20ec0098601024624bc305811b0242049c41e8129025e122c024882c809b01342148b3102b62a92026cb3502b62aa2024c3f90a660aac09a804908221bbc37181d9019205bc0ae84290289012607c8090807b002c09188f7004e001c01e800b0f8a04a403a869d119d00f601387c5001600cc09388348067048c497401b801e004c0978180801f001400380270f8a004c09783ef003605cc0c4800f031600be0ad80ac801f001409780270242382c05d802f001e004401e812a800f004c0978007000a00cc0448172807b09140544033800a04bc09180271766003402a83ef0476022a015c001006a034c02581230242030c0b8401b825e00140444007802604bc062812f0026001a00bc1611675004e02b812f0246009c0908013008a005c00d80330056012400f403986662b12019c7c5125a01da015c013000200d4069804b00ae048c09083c3090200ac006840919aa16dc308402b8026000402b80d3006a0f0c2408121004e048c097801700360114002837109b21024010c01100f6007e03b87c48037000401a80d3106e0dc41b684d90786006a00bc013000200d4069804b00ae04bc0918121002e0d140ce80df003e01341e180cc803f000401a80d3000a04bc0908e4700d20f0c6448481017210c200bc01301a600140978123004e048400b80211c8d005e013812f0026001406980170066014a00bc013009604bc0908c810246009c0f48017003e036c4d48c2501dd007e0258005025e0484296861119121d1200bc227021d004e01381230026007c03a8005002e00864d4819b033a0d2464440178242009c091812f00ae004c00f80750042001405a8c8100160dc465e836d09aa005c01580391b761b540598254807301ec0f481cb044e052a015c02309b201d41e483d1134610c420483491bfe066a00fc01300ea0084002812f0242007a010c12f0242182c0278068803f007c019834501be32042e48c88803f32f41b6807300fa007a009c005024204bc02d803906e213640168157016a015c0108123004e24bc01e85fd01aa019c008807b00261c840154013825e048401c8745004e048c02b80b502ae0dc426c80670026004401683c901d203040464067807200b438e840907a100f6090812f00b600b40aa800b0246009c033803d163624bc0378aba807b00e41b884d709aa32f4723807f0b6100e601c803d01b1016e02d8549000a016c0538067004e023c019803d0119023e02d80a7025e04841b88cbd06da135426b85b101ba01fe11d859480cf048c013883700cd016e013800b000a048c497812f016a015c0108121190201fc30585fd01aa181401580b7106e05445d980af05120dc41b685c903d20a5426c8255053e0a842188207012a016c715407f804e048c03f8033007a20dc013808d89e21f1203fc02700160014091892f025e04841b6802302aa019c55d8b1b00df) (ReplayFast.packedGroup 4 0x26c2cf859b163d006e0908027025e008400280190026007c0b980bb0035007e091812f0042009c09080bf1d220df46f5801e8047271c4df81390286270c05f8952802f0064003800f01a6008c009812f0246009c09081710056005c0cb801a80430064007800702ee009436e8021078e00aa012c007001e012c0bb8019000a004c0978123004e048400b83c701ca0c7c014802d02e50086007804b0032004c0978123004e048401b8029003706240c5802f0f89005e00780d3000e008c0b880190002012c0918121002d006600d8019024604bc734801300422c2c57f813d14ad0086300800300660064031803e8037008400d8005025e009c04580db0042006c0038005025e048c01380248067008400d8123025e001c0078e690c020014497804b0026009c001803b00720096045803300a900863008123025e003c7348005125e012c00980270006008401d80410071008601387c5001e1804013800b000e0064031801b0006048c0978e690c0e0014030812103ce09540ef80fb169e054441b80d103222eac0af806b1492307a00dc123025e003c734804b0026079c01d8027025e003c003801900c2006c06981230c0e180409980b9004206bc0f38063001624bc00287c501a2039c055402182a2044c0a9401b8c0200640318123025e))) (q (ReplayFast.packedGroup 3 0xd44596400f8242000c097812306fa00241bd84d506e2001c3078022801b0df4004810102fa05dc0bd80b11bd60052005c2d7000d000e00280070c1e04bc0138003001605cc10780448017001c097802702420b4c0164003800e078c00580070c06000c307812f0246009c49781690f8a03b40a080a280170014003860f025e048c0138121001605cc006803501a626a40a8837106da05e426c83c30319003616580068017001c097812305960072003c12f0246009c090800b0026001c00780050096018400c80210046005c1e283b5003e05cc08a80470176062c00d801d176600340188055011608c408887350f8a) (q (ReplayFast.packedGroup 2 0xc003860f025e2c140c98b1080070004003860f025e048c09080bf01fa05aa000c0270f8a04bc003860f004e000c7488121024602fc1be800906f613541b88015002200d40698001001a065c0078171078e1c746f58005125e1824030809f00ba18340058012802b2af455b81431471004e093804d107a) (ReplayFast.packedGroup 0 0x2078c00340018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20484 : (runProg 6 (evenMask 217) (s20484,get4 s20484 0) p20484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h62 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s20484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5168 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),Z6536,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2116 109),(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u65 Z232 65),Z5521,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1353,Z1353⟩,(R u109 Z2328 109),Z3452⟩,⟨⟨Z478,(R (R Z5736 u62 62) u126 126),Z478,Z478⟩,⟨(R u93 Z1496 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨(R Z693 u16 16),Z6172,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1815 u97 97),Z2796,(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5229,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1173 u24 24),(R Z6624 u40 40),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u108 Z2177 108),Z3234⟩,⟨⟨Z291,(R (R Z5565 u39 39) u103 103),Z291,Z291⟩,⟨Z1403,(R (R Z7201 u16 16) u80 80),Z1403,Z1403⟩,(R u45 Z2386 45),Z3500⟩,⟨⟨Z511,(R (R Z5800 u62 62) u126 126),Z511,Z511⟩,⟨(R u93 Z1534 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2604 113),Z3830⟩,⟨⟨Z776,Z6252,Z776,Z776⟩,(R u108 Z1855 108),(R (R Z2864 u24 24) u40 40),(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5288 u39 39) u103 103),Z88,Z88⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z6771 u40 40),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R u108 Z2269 108),Z3298⟩,⟨⟨Z340,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z340,Z340⟩,⟨(R u84 Z1441 84),(R (R Z7303 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u108 Z2466 108),Z3585⟩,⟨⟨Z550,(R (R Z5848 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1583 93),(R Z7746 u40 40),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 (R u84 Z2663 84) 124),Z3883⟩,⟨⟨(R u84 Z967 84),(R (R Z6312 u16 16) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1948 u40 40),Z2946,(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5447,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R Z6831 u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2298 45),Z3339⟩,⟨⟨Z392,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z392,Z392⟩,⟨(R u29 Z1470 29),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3651⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6008,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1723,(R Z2758 u62 62),Z4769⟩,⟨⟨(R u84 Z1031 84),Z6412,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2068,(R Z3023 u60 60),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5176 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1125 88),Z6564,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R Z2133 u97 97),(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z261,Z5531,Z261,Z261⟩,⟨Z1357,(R (R Z7081 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2333 45),Z3462⟩,⟨⟨Z491,(R (R Z5748 u62 62) u126 126),Z491,Z491⟩,⟨Z1500,(R (R Z7456 u16 16) u80 80),Z1500,Z1500⟩,Z2574,Z3763⟩,⟨⟨(R Z719 u80 80),Z6184,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1822,Z2828,(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1181 88),Z6676,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2209,Z3259⟩,⟨⟨Z296,(R (R Z5586 u62 62) u126 126),Z296,Z296⟩,⟨Z1409,Z7255,Z1409,Z1409⟩,(R u109 Z2411 109),Z3528⟩,⟨⟨Z522,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z522,Z522⟩,⟨(R u29 Z1555 29),(R (R Z7485 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3849⟩,⟨⟨(R Z908 u17 17),Z6272,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1860,(R u88 Z2882 88),(R (R Z4977 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5299,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1242 88),(R (R Z6779 u16 16) u80 80),(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u124 (R u108 Z2276 108) 124),(R u124 Z3309 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z5652 u62 62) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u124 Z1446 124),(R Z7345 u40 40),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R Z2485 u80 80),Z3614⟩,⟨⟨Z556,(R (R Z5864 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1593 93),(R Z7811 u40 40),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 (R u84 Z2672 84) 124),Z4738⟩,⟨⟨Z980,(R (R Z6328 u16 16) u80 80),Z980,Z980⟩,Z1957,(R u124 Z2975 124),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨Z148,(R (R Z5456 u39 39) u103 103),Z148,Z148⟩,⟨(R Z1304 u81 81),(R Z6857 u40 40),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2314 109),Z3357⟩,⟨⟨Z406,(R (R Z5696 u62 62) u126 126),Z406,Z406⟩,⟨(R u93 Z1484 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3679⟩,⟨⟨(R u108 Z595 108),Z6024,(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1737 u33 33),Z2770,Z4800⟩,⟨⟨(R u84 Z1039 84),Z6432,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2074,(R u124 Z3029 124),(R (R Z5125 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5188 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6584,Z1146,Z1146⟩,(R Z2158 u44 44),(R u124 Z3100 124)⟩,⟨⟨Z267,(R (R Z5543 u39 39) u103 103),Z267,Z267⟩,⟨Z1368,(R (R Z7191 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2356 109),Z3467⟩,⟨⟨Z498,(R (R Z5764 u39 39) u103 103),Z498,Z498⟩,⟨(R u29 Z1505 29),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),Z3794⟩,⟨⟨Z724,Z6212,Z724,Z724⟩,Z1845,(R Z2837 u103 103),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5257,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6704,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,(R u108 Z2219 108),Z3264⟩,⟨⟨Z302,(R (R Z5600 u39 39) u103 103),Z302,Z302⟩,⟨Z1413,(R Z7269 u40 40),Z1413,Z1413⟩,(R u109 Z2424 109),Z3538⟩,⟨⟨Z536,(R (R Z5827 u39 39) u103 103),Z536,Z536⟩,⟨(R u29 Z1565 29),Z7688,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2626,Z3856⟩,⟨⟨(R u84 Z924 84),Z6288,(R u84 Z924 84),(R u84 Z924 84)⟩,(R u45 Z1880 45),Z2887,Z4985⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5312 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u124 (R u108 Z2282 108) 124),Z3321⟩,⟨⟨Z354,Z5662,Z354,Z354⟩,⟨(R u124 Z1452 124),(R Z7372 u40 40),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2496 49),Z3618⟩,⟨⟨Z561,Z5968,Z561,Z561⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2714 113),Z4753⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z6341 u16 16) u80 80),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z1968,(R u124 Z2988 124),Z5064⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5484 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1321,(R (R Z6944 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2319 109),Z3397⟩,⟨⟨(R u65 Z441 65),Z5718,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2530 49),Z3716⟩,⟨⟨(R Z612 u80 80),Z6052,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1762 u97 97),(R Z2782 u126 126),Z4826⟩,⟨⟨(R u93 Z1076 93),Z6496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2080 u103 103),(R u124 Z3034 124),(R (R Z5140 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5213,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1169 u24 24),Z6600,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2171,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z284,(R (R Z5559 u39 39) u103 103),Z284,Z284⟩,⟨Z1383,(R (R Z7196 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2362 109),Z3493⟩,⟨⟨Z504,(R (R Z5789 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1528 93),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2589 49),Z3811⟩,⟨⟨(R Z771 u80 80),Z6228,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1850,Z2841,Z4910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5279,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z6764 u16 16) u80 80),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,(R u108 Z2225 108),Z3284⟩,⟨⟨(R Z326 u39 39),Z5618,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1425,(R (R Z7298 u16 16) u80 80),Z1425,Z1425⟩,(R (R Z2458 u16 16) u44 44),Z3575⟩,⟨⟨Z543,(R (R Z5834 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1569 29),(R Z7706 u40 40),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2652 u20 20) u60 60),Z3868⟩,⟨⟨(R Z934 u81 81),(R (R Z6300 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R Z1920 u97 97) u103 103),(R u113 Z2928 113),(R (R Z5004 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5435 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u124 (R u108 Z2287 108) 124),Z3328⟩,⟨⟨(R u88 Z382 88),Z5674,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u124 Z1458 124),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨Z567,Z5988,Z567,Z567⟩,(R (R Z1631 u16 16) u24 24),Z2744,(R (R Z4760 u39 39) u103 103)⟩,⟨⟨(R u84 Z1025 84),(R (R Z6348 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1974,Z3018,(R (R Z5094 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5497 u62 62) u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1341,Z7064,Z1341,Z1341⟩,(R u109 Z2323 109),Z3427⟩,⟨⟨Z459,(R (R Z5728 u39 39) u103 103),Z459,Z459⟩,⟨(R u93 Z1492 93),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6104,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1789 u33 33),(R Z2786 u126 126),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R Z1091 u81 81),Z6516,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u45 Z2084 45),(R u124 Z3079 124),Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1119 u24 24),(R Z6540 u40 40),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2121 109),(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z5524 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R (R Z7076 u16 16) u80 80),Z1354,Z1354⟩,Z2329,Z3454⟩,⟨⟨Z483,Z5739,Z483,Z483⟩,⟨(R u93 Z1497 93),(R (R Z7452 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2556 113),Z3760⟩,⟨⟨(R Z694 u16 16),(R (R Z6174 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1817 u97 97) u103 103),Z2815,(R (R Z4857 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5233 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1175 88),Z6660,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2180,Z3235⟩,⟨⟨Z293,(R (R Z5570 u62 62) u126 126),Z293,Z293⟩,⟨Z1406,(R Z7240 u40 40),Z1406,Z1406⟩,(R u45 Z2394 45),Z3503⟩,⟨⟨Z512,(R (R Z5816 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1552 u126 126),(R (R Z7478 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2605 113),Z3841⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6256,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1856,(R (R Z2866 u24 24) u40 40),Z4953⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6773,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,(R u124 (R u108 Z2271 108) 124),Z3300⟩,⟨⟨Z343,(R (R Z5631 u39 39) u103 103),Z343,Z343⟩,⟨Z1442,(R (R Z7305 u16 16) u80 80),Z1442,Z1442⟩,(R u108 Z2467 108),Z3589⟩,⟨⟨Z551,(R (R Z5852 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1590 93),(R Z7770 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z2665 124),Z3885⟩,⟨⟨(R u84 Z970 84),(R (R Z6314 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1951,Z2956,(R (R Z5032 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R Z6840 u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2303 45),Z3341⟩,⟨⟨(R u88 Z395 88),(R (R Z5686 u39 39) u103 103),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u29 Z1472 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2522,Z3656⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6012,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1727,(R Z2760 u62 62),Z4772⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6416,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2070,(R Z3024 u60 60),Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5177,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1133 88),Z6568,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2136,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z262,(R (R Z5534 u39 39) u103 103),Z262,Z262⟩,⟨Z1358,(R (R Z7173 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2334 45),Z3463⟩,⟨⟨Z492,Z5749,Z492,Z492⟩,⟨(R u29 Z1501 29),(R (R Z7457 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2575,Z3764⟩,⟨⟨(R Z720 u80 80),Z6192,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1828,Z2831,(R (R Z4876 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5249,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1184 88),Z6680,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R Z2212 u44 44),Z3260⟩,⟨⟨Z297,Z5592,Z297,Z297⟩,⟨Z1410,(R Z7257 u40 40),Z1410,Z1410⟩,(R u109 Z2412 109),Z3531⟩,⟨⟨Z525,(R (R Z5822 u39 39) u103 103),Z525,Z525⟩,⟨(R u29 Z1556 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),Z3852⟩,⟨⟨(R u84 Z920 84),Z6276,(R u84 Z920 84),(R u84 Z920 84)⟩,(R u108 Z1861 108),(R u88 Z2884 88),Z4979⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5301 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1243 88),(R (R Z6782 u16 16) u80 80),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u124 (R u108 Z2278 108) 124),(R Z3314 u126 126)⟩,⟨⟨(R Z350 u103 103),(R (R Z5655 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z7354 u40 40),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u49 Z2490 49),Z3615⟩,⟨⟨Z557,(R (R Z5868 u62 62) u126 126),Z557,Z557⟩,(R u93 Z1594 93),(R u124 (R u84 Z2674 84) 124),Z4744⟩,⟨⟨(R Z988 u81 81),(R (R Z6330 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1961,(R u124 Z2976 124),(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5462 u62 62) u126 126),Z159,Z159⟩,⟨Z1307,(R Z6861 u40 40),Z1307,Z1307⟩,(R u109 Z2315 109),Z3359⟩,⟨⟨(R u1 Z408 1),(R (R Z5703 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),Z3708⟩,⟨⟨(R u108 Z600 108),Z6032,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1759 u97 97),Z2773,(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z1042,Z6436,Z1042,Z1042⟩,Z2076,(R u124 Z3030 124),(R (R Z5130 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5192 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z6588,Z1148,Z1148⟩,(R Z2159 u44 44),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z275,(R (R Z5549 u62 62) u126 126),Z275,Z275⟩,⟨Z1369,(R (R Z7192 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2357 109),Z3488⟩,⟨⟨Z501,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z501,Z501⟩,⟨(R u29 Z1506 29),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),Z3797⟩,⟨⟨(R Z746 u16 16),Z6216,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u108 Z1846 108),(R Z2838 u103 103),(R (R Z4882 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5260 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1230 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u108 Z2220 108),Z3272⟩,⟨⟨Z305,Z5601,Z305,Z305⟩,⟨Z1414,(R (R Z7294 u16 16) u80 80),Z1414,Z1414⟩,Z2435,Z3542⟩,⟨⟨Z537,(R (R Z5828 u39 39) u103 103),Z537,Z537⟩,⟨(R u29 Z1566 29),(R Z7689 u40 40),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2628,Z3857⟩,⟨⟨Z926,Z6292,Z926,Z926⟩,(R (R Z1894 u33 33) u39 39),(R u49 Z2895 49),(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5429 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1247 88),(R (R Z6787 u16 16) u80 80),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u124 (R u108 Z2284 108) 124),Z3323⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5664 u39 39) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7394,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3619⟩,⟨⟨Z562,(R (R Z5970 u16 16) u80 80),Z562,Z562⟩,(R Z1628 u24 24),(R u113 Z2719 113),Z4754⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z6342 u16 16) u80 80),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z1971,(R Z2997 u126 126),Z5069⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1322,(R Z7015 u40 40),Z1322,Z1322⟩,(R u109 Z2320 109),Z3399⟩,⟨⟨(R u65 Z446 65),(R (R Z5723 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z3719⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6080,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1763 u97 97),Z2783,Z4827⟩,⟨⟨(R u93 Z1077 93),Z6500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2081 u103 103),(R u124 Z3035 124),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5214 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1170 u24 24),(R Z6612 u40 40),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u108 Z2173 108),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z287,(R (R Z5560 u39 39) u103 103),Z287,Z287⟩,⟨Z1394,(R (R Z7197 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2364 109),Z3495⟩,⟨⟨Z507,(R (R Z5792 u39 39) u103 103),Z507,Z507⟩,⟨(R u93 Z1529 93),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2590 49),Z3813⟩,⟨⟨(R Z772 u80 80),(R (R Z6234 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u108 Z1852 108),Z2842,(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5283 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z6766,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,Z2231,(R u124 Z3295 124)⟩,⟨⟨Z328,(R (R Z5623 u62 62) u126 126),Z328,Z328⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z7299 u16 16) u40 40) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R (R Z2459 u16 16) u40 40),Z3579⟩,⟨⟨Z544,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z544,Z544⟩,⟨(R u93 Z1580 93),(R Z7709 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2653 u20 20) u60 60),Z3875⟩,⟨⟨Z936,(R (R Z6306 u16 16) u80 80),Z936,Z936⟩,Z1924,(R u113 Z2933 113),Z5005⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5441 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1278 u17 17),(R (R Z6791 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u124 (R u108 Z2288 108) 124),Z3333⟩,⟨⟨(R u88 Z385 88),(R (R Z5678 u62 62) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨Z568,Z5992,Z568,Z568⟩,(R (R Z1632 u16 16) u24 24),Z2750,Z4761⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6360,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z1975,(R Z3020 u60 60),Z5098⟩⟩,⟨⟨⟨Z189,(R (R Z5504 u62 62) u126 126),Z189,Z189⟩,⟨Z1342,(R (R Z7069 u16 16) u80 80),Z1342,Z1342⟩,(R u109 Z2324 109),Z3434⟩,⟨⟨Z471,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z471,Z471⟩,⟨(R u93 Z1493 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3735⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6120,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1812 u97 97) u103 103),Z2787,Z4837⟩,⟨⟨Z1095,Z6520,Z1095,Z1095⟩,(R u45 Z2089 45),(R u124 (R u108 Z3081 108) 124),(R (R Z5163 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5171 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1121 u24 24),Z6548,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2122 109),(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z244,Z5528,Z244,Z244⟩,⟨Z1355,(R (R Z7078 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2330 45),Z3455⟩,⟨⟨Z486,(R (R Z5741 u62 62) u126 126),Z486,Z486⟩,⟨(R u93 Z1498 93),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨(R Z695 u16 16),(R (R Z6176 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1818,Z2818,Z4864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5239 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1177 88),Z6664,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2182,Z3237⟩,⟨⟨Z294,(R (R Z5575 u62 62) u126 126),Z294,Z294⟩,⟨Z1407,Z7248,Z1407,Z1407⟩,(R u45 Z2395 45),Z3505⟩,⟨⟨Z518,(R (R Z5817 u39 39) u103 103),Z518,Z518⟩,⟨Z1553,(R (R Z7481 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2612 113),Z3843⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6260,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u108 Z1858 108),Z2869,(R (R Z4958 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5291 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z6774,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R u124 (R u108 Z2274 108) 124),(R u124 Z3307 124)⟩,⟨⟨Z347,(R (R Z5636 u62 62) u126 126),Z347,Z347⟩,⟨(R u124 Z1443 124),(R (R Z7306 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u108 Z2472 108),Z3596⟩,⟨⟨Z554,(R (R Z5858 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1591 93),(R Z7774 u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u84 Z2669 84) 124),Z3886⟩,⟨⟨(R u84 Z971 84),(R (R Z6316 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1953,(R (R Z2968 u60 60) u62 62),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5452 u62 62) u126 126),Z141,Z141⟩,⟨(R u93 Z1293 93),Z6843,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2312 45),Z3351⟩,⟨⟨(R u88 Z398 88),(R (R Z5691 u62 62) u126 126),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u29 Z1474 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2523 49),Z3665⟩,⟨⟨Z593,Z6016,Z593,Z593⟩,(R Z1735 u33 33),Z2763,Z4775⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z6420 u40 40),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2071,(R u124 Z3026 124),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5179,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1134 88),(R Z6572 u40 40),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2156,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z263,(R (R Z5540 u62 62) u126 126),Z263,Z263⟩,⟨Z1359,(R Z7180 u40 40),Z1359,Z1359⟩,(R u45 Z2336 45),Z3464⟩,⟨⟨Z496,(R (R Z5752 u62 62) u126 126),Z496,Z496⟩,⟨(R u29 Z1502 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R Z721 u80 80),Z6196,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1834,(R Z2834 u103 103),(R (R Z4877 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5250 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z6692,Z1190,Z1190⟩,(R u108 Z2217 108),Z3261⟩,⟨⟨Z299,Z5594,Z299,Z299⟩,⟨Z1411,(R Z7266 u40 40),Z1411,Z1411⟩,(R u109 Z2420 109),Z3534⟩,⟨⟨Z531,(R (R Z5824 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1557 29),(R (R Z7487 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2616 113),Z3854⟩,⟨⟨(R u84 Z922 84),Z6280,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u108 Z1862 108),(R u88 Z2885 88),Z4980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5302,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z6783 u16 16) u80 80),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,(R u124 (R u108 Z2280 108) 124),Z3318⟩,⟨⟨(R Z351 u103 103),Z5659,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u124 Z1449 124),(R Z7362 u40 40),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2491 49),Z3616⟩,⟨⟨Z558,(R (R Z5871 u62 62) u126 126),Z558,Z558⟩,(R u93 Z1595 93),(R u49 Z2682 49),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z6332 u16 16) u80 80),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z1962,(R u124 Z2986 124),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5463,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1309,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1309,Z1309⟩,(R u109 Z2316 109),Z3390⟩,⟨⟨(R u65 Z434 65),Z5704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨(R u108 Z606 108),Z6036,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1760 u97 97),Z2776,(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6440,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2078 u103 103),(R u124 Z3031 124),(R (R Z5136 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5209,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1165,Z6592,Z1165,Z1165⟩,(R u108 Z2164 108),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z281,(R (R Z5551 u39 39) u103 103),Z281,Z281⟩,⟨Z1370,(R (R Z7193 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2359 109),Z3489⟩,⟨⟨Z502,(R (R Z5767 u39 39) u103 103),Z502,Z502⟩,⟨(R u29 Z1508 29),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49),Z3799⟩,⟨⟨(R Z747 u16 16),Z6220,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1847,(R Z2839 u103 103),(R (R Z4899 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5266 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1231 88),(R (R Z6749 u16 16) u80 80),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u108 Z2223 108),Z3273⟩,⟨⟨Z308,(R (R Z5606 u62 62) u126 126),Z308,Z308⟩,⟨Z1416,(R (R Z7296 u16 16) u80 80),Z1416,Z1416⟩,(R (R Z2456 u40 40) u44 44),Z3559⟩,⟨⟨Z539,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z539,Z539⟩,⟨(R u29 Z1567 29),Z7695,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2650 u20 20) u60 60),Z3861⟩,⟨⟨Z927,(R (R Z6294 u16 16) u80 80),Z927,Z927⟩,(R u109 Z1905 109),Z2916,Z4998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5431,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1251 88),(R (R Z6788 u16 16) u80 80),(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u124 (R u108 Z2285 108) 124),Z3324⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5668,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u124 Z1455 124),(R (R Z7400 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨Z563,(R (R Z5972 u16 16) u80 80),Z563,Z563⟩,(R Z1629 u16 16),(R u113 Z2720 113),Z4755⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z6343 u16 16) u80 80),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z1972,Z2999,(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5487 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1323,(R (R Z7038 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2321 109),Z3417⟩,⟨⟨(R u65 Z447 65),(R (R Z5725 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),(R (R Z7443 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z3722⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6084,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1765,(R Z2784 u126 126),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨(R u93 Z1082 93),(R Z6504 u40 40),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2082,Z3044,(R (R Z5146 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5220 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1171 u24 24),(R Z6616 u40 40),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u108 Z2175 108),Z3211⟩,⟨⟨Z288,(R (R Z5562 u39 39) u103 103),Z288,Z288⟩,⟨Z1396,(R (R Z7198 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2383 45),Z3496⟩,⟨⟨Z508,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z508,Z508⟩,⟨(R u93 Z1531 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2591 49),Z3823⟩,⟨⟨(R Z773 u80 80),(R (R Z6236 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u108 Z1853 108),Z2845,(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5285 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1235 88),Z6768,(R u88 Z1235 88),(R u88 Z1235 88)⟩,Z2235,(R u124 Z3296 124)⟩,⟨⟨Z331,(R (R Z5626 u39 39) u103 103),Z331,Z331⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7301 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3581⟩,⟨⟨Z545,Z5839,Z545,Z545⟩,⟨(R u93 Z1581 93),(R Z7733 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2654 u20 20) u60 60),Z3880⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6308 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1931,(R u113 Z2934 113),(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5442,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2290 108),Z3335⟩,⟨⟨(R u88 Z389 88),(R (R Z5680 u39 39) u103 103),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1468 29),(R (R Z7413 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨Z573,Z5996,Z573,Z573⟩,(R Z1655 u80 80),Z2753,(R (R Z4766 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6392,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z1976,(R Z3021 u60 60),(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5508 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z7072 u16 16) u80 80),Z1345,Z1345⟩,(R u109 Z2325 109),Z3437⟩,⟨⟨Z472,(R (R Z5731 u39 39) u103 103),Z472,Z472⟩,⟨(R u93 Z1494 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6140 u40 40),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1813 u97 97) u103 103),Z2789,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨Z1102,Z6524,Z1102,Z1102⟩,(R u109 Z2110 109),(R u124 (R u108 Z3084 108) 124),(R (R Z5165 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5174,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1124 88),Z6556,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u109 Z2128 109),(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z247,(R (R Z5530 u62 62) u126 126),Z247,Z247⟩,⟨Z1356,(R (R Z7080 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2331 45),Z3460⟩,⟨⟨Z488,(R (R Z5745 u62 62) u126 126),Z488,Z488⟩,⟨(R u93 Z1499 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨(R Z718 u80 80),Z6180,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1821,Z2822,(R (R Z4866 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5245 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1180 88),Z6668,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2189,Z3258⟩,⟨⟨Z295,(R (R Z5582 u62 62) u126 126),Z295,Z295⟩,⟨Z1408,(R Z7249 u40 40),Z1408,Z1408⟩,(R u45 Z2398 45),Z3506⟩,⟨⟨Z519,(R (R Z5819 u39 39) u103 103),Z519,Z519⟩,⟨(R u29 Z1554 29),(R (R Z7484 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z3848⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6264 u40 40),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u108 Z1859 108),(R u88 Z2876 88),(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5296 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1241 88),Z6777,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u108 Z2275 108),(R u124 Z3308 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5648 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 Z1444 84),Z7323,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u108 Z2478 108),Z3613⟩,⟨⟨Z555,(R (R Z5862 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1592 93),(R Z7803 u40 40),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 Z2671 124),Z4733⟩,⟨⟨Z979,(R (R Z6326 u16 16) u80 80),Z979,Z979⟩,Z1954,(R Z2970 u60 60),(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨Z146,Z5453,Z146,Z146⟩,⟨(R u93 Z1299 93),(R Z6848 u40 40),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2313 109),Z3352⟩,⟨⟨(R Z401 u80 80),Z5694,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),Z3672⟩,⟨⟨Z594,Z6020,Z594,Z594⟩,(R Z1736 u33 33),Z2764,(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6428,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z2072,(R u124 Z3028 124),Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5181 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1135 88),Z6580,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2157 u44 44),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z264,Z5541,Z264,Z264⟩,⟨Z1360,(R (R Z7189 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2338 45),Z3465⟩,⟨⟨Z497,(R (R Z5762 u39 39) u103 103),Z497,Z497⟩,⟨(R u29 Z1503 29),(R (R Z7460 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2577 49),Z3793⟩,⟨⟨Z722,Z6200,Z722,Z722⟩,(R Z1842 u44 44),(R Z2836 u103 103),(R (R Z4879 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5256 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z6696,Z1200,Z1200⟩,(R u108 Z2218 108),Z3263⟩,⟨⟨Z300,(R (R Z5596 u62 62) u126 126),Z300,Z300⟩,⟨Z1412,(R Z7267 u40 40),Z1412,Z1412⟩,(R u109 Z2421 109),Z3536⟩,⟨⟨Z535,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z535,Z535⟩,⟨(R u29 Z1564 29),(R Z7607 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z3855⟩,⟨⟨(R u84 Z923 84),Z6284,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1867,(R u88 Z2886 88),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5308 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z6784 u16 16) u80 80),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,(R u108 Z2281 108),Z3320⟩,⟨⟨Z353,(R (R Z5661 u62 62) u126 126),Z353,Z353⟩,⟨Z1451,(R Z7371 u40 40),Z1451,Z1451⟩,(R u49 Z2492 49),Z3617⟩,⟨⟨Z560,Z5964,Z560,Z560⟩,Z1606,(R u113 Z2708 113),Z4751⟩,⟨⟨(R u84 Z1018 84),(R (R Z6340 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1963,(R u124 Z2987 124),Z5058⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5481 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1318,(R (R Z6941 u16 16) u80 80),Z1318,Z1318⟩,(R u109 Z2318 109),Z3395⟩,⟨⟨(R u65 Z440 65),(R (R Z5707 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z3712⟩,⟨⟨(R u108 Z607 108),(R (R Z6044 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1761 u97 97),(R Z2781 u126 126),(R (R Z4824 u62 62) u126 126)⟩,⟨⟨(R u93 Z1070 93),Z6444,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2079 u103 103),(R u124 Z3032 124),Z5137⟩⟩⟩,⟨⟨⟨⟨Z35,Z5211,Z35,Z35⟩,⟨Z1167,Z6596,Z1167,Z1167⟩,(R u108 Z2166 108),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z282,(R (R Z5557 u62 62) u126 126),Z282,Z282⟩,⟨Z1380,(R (R (R Z7194 u16 16) u40 40) u80 80),Z1380,Z1380⟩,(R u109 Z2360 109),Z3491⟩,⟨⟨Z503,(R (R Z5784 u62 62) u126 126),Z503,Z503⟩,⟨(R u93 Z1527 93),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨(R Z748 u16 16),Z6224,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u108 Z1849 108),Z2840,(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5269 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z6756 u40 40),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,(R u108 Z2224 108),Z3274⟩,⟨⟨Z314,(R (R Z5609 u39 39) u103 103),Z314,Z314⟩,⟨Z1419,(R (R Z7297 u16 16) u80 80),Z1419,Z1419⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3572⟩,⟨⟨Z541,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),Z541,Z541⟩,⟨(R u29 Z1568 29),(R Z7697 u40 40),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2651 u20 20),Z3866⟩,⟨⟨Z929,(R (R Z6296 u16 16) u80 80),Z929,Z929⟩,(R u109 Z1906 109),(R u113 Z2927 113),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R (R Z6789 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 Z2286 108),Z3326⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5670 u62 62) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z7402 u16 16) u80 80),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u113 Z2507 113),Z3633⟩,⟨⟨Z565,Z5980,Z565,Z565⟩,(R (R Z1630 u16 16) u24 24),Z2731,Z4757⟩,⟨⟨(R u84 Z1023 84),(R (R Z6344 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1973,Z3011,Z5089⟩⟩,⟨⟨⟨Z178,(R (R Z5492 u62 62) u126 126),Z178,Z178⟩,⟨Z1327,(R (R Z7053 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2322 109),Z3422⟩,⟨⟨Z455,(R (R Z5726 u39 39) u103 103),Z455,Z455⟩,⟨(R u93 Z1491 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3724⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6096,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z1788 u33 33) u39 39),(R Z2785 u126 126),Z4831⟩,⟨⟨(R u93 Z1083 93),Z6512,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2083,Z3051,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5227 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),(R Z6620 u40 40),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u108 Z2176 108),Z3216⟩,⟨⟨Z290,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z290,Z290⟩,⟨Z1400,(R (R Z7200 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2385 45),Z3498⟩,⟨⟨Z509,(R (R Z5795 u39 39) u103 103),Z509,Z509⟩,⟨(R u93 Z1532 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2602 113),Z3829⟩,⟨⟨(R Z774 u80 80),Z6244,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1854,Z2851,Z4924⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5286 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1236 88),Z6770,(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2241,(R u124 Z3297 124)⟩,⟨⟨Z334,(R (R Z5628 u39 39) u103 103),Z334,Z334⟩,⟨Z1440,(R (R Z7302 u16 16) u80 80),Z1440,Z1440⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3582⟩,⟨⟨Z546,(R (R Z5841 u62 62) u126 126),Z546,Z546⟩,⟨(R u93 Z1582 93),(R Z7742 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2659 124),Z3881⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6310 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1943,Z2942,Z5017⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5446 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z6809,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2297 45),Z3337⟩,⟨⟨(R u88 Z391 88),(R (R Z5683 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1469 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2515 113),Z3649⟩,⟨⟨Z579,(R Z6000 u40 40),Z579,Z579⟩,Z1712,(R Z2755 u62 62),Z4767⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6408,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2067,(R Z3022 u60 60),(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5519 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R Z7073 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2326 109),Z3451⟩,⟨⟨Z475,Z5734,Z475,Z475⟩,⟨(R u93 Z1495 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨Z671,Z6148,Z671,Z671⟩,(R (R Z1814 u97 97) u103 103),Z2792,(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z1114,Z6528,Z1114,Z1114⟩,(R u109 Z2115 109),(R u124 Z3085 124),(R (R Z5166 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20484 ok20484)
